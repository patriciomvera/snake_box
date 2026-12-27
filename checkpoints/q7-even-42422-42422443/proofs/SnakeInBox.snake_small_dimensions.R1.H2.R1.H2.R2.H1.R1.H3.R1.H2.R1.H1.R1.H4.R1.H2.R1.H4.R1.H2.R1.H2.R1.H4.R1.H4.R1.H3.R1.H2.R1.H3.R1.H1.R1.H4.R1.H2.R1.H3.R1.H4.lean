import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s38130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952545) (lf 9003001974662858768392) (lf 57349)) (node (lf 1564823) (lf 1135002774548742190) (lf 9002893904764476096550) (lf 1564823)) (node (lf 12027664488512300269574) (lf 8265105211006091182126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925283) (lf 118753631862820) (lf 1925283) (lf 1925283))) (node (node (lf 1188972292932182020) (lf 3359031) (lf 8560181039900245147660) (lf 1188972292932182020)) (node (lf 1400875) (lf 1117010368419266646) (lf 891813888537444408) (lf 1400875)) (node (lf 5302214727) (lf 8855401031261475225664) (lf 5302214727) (lf 5302214727)) (node (lf 15772246187) (lf 990896933730746424) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 3309923) (lf 9002893894868871446548) (lf 10134659219)) (node (lf 16443187349) (lf 9298023783451228373008) (lf 990899677409542212) (lf 16443187349)) (node (lf 65426915254343) (lf 105015709261880) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1098989367538212938) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 981891930814890000) (lf 909834881834975268) (lf 10537361555)) (node (lf 68723839311931) (lf 8855401011470265925660) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 909832137485139980) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 945830694041714696) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597575) (lf 3178761) (lf 801717702841630732) (lf 1597575)) (node (lf 1319057) (lf 864793393975787578) (lf 6936804527508742930474) (lf 1319057)) (node (lf 15638143175) (lf 8265069186607118663734) (lf 15638143175) (lf 15638143175)) (node (lf 15638241477) (lf 860290894061338662) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403029131) (lf 3522881) (lf 990868891083964428) (lf 10403029131)) (node (lf 1400973) (lf 1135039058432458864) (lf 9003002001051137835064) (lf 1400973)) (node (lf 6510206993) (lf 8855401038958056620110) (lf 6510206993) (lf 6510206993)) (node (lf 16040943823) (lf 891820491177246788) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243039678521843716) (lf 3457393) (lf 972858890620960788) (lf 1243039678521843716)) (node (lf 101717107957911) (lf 9150548910053085855760) (lf 7969939306820854759498) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1004400582565707784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393817) (lf 1044953867785855064) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 51129237020685) (lf 864780749122306076) (lf 1044950569250865188) (lf 51129237020685)) (node (lf 12953559197) (lf 1080963973643681832) (lf 12953559197) (lf 12953559197)) (node (lf 139103053766813) (lf 1099000914021089292) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975676) (lf 6936741458422261956616) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 7969741114352389636108) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 963875884313002048) (lf 9003001993354556440618) (lf 10773348921001831055364)) (node (lf 7181262859) (lf 8265006138411358617658) (lf 7181262859) (lf 7181262859)) (node (lf 16040911015) (lf 1044940128051331110) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537279629) (lf 3342673) (lf 7748380189865518874644) (lf 10537279629)) (node (lf 96218744414351) (lf 79170474672144) (lf 909830486070214716) (lf 96218744414351)) (node (lf 133605361377491) (lf 1135024762163740756) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255348851) (lf 1044942872669577284) (lf 8255348851) (lf 8255348851))) (node (node (lf 1761431) (lf 3187075) (lf 1098969576328445988) (lf 1761431)) (node (lf 1405189058732695592) (lf 1116978477548240924) (lf 972892975481421906) (lf 1405189058732695592)) (node (lf 16711885015) (lf 945830694914506760) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283609) (lf 134153237332076) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 103914654638221) (lf 107214597963816) (lf 7453250308979743342630) (lf 103914654638221)) (node (lf 1564855) (lf 963883575726948392) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 972858889748545556) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 8117396129536604045320) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 828739304498331660) (lf 9597689991)) (node (lf 1035927981061849222) (lf 1135020368882270286) (lf 1098976173398786098) (lf 1035927981061849222)) (node (lf 7315480645) (lf 9298167921729048674362) (lf 7315480645) (lf 7315480645)) (node (lf 16712016103) (lf 1004410480989077554) (lf 16712016103) (lf 16712016103))) (node (node (lf 13892968591) (lf 3359067) (lf 9002839851673342902292) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 8264961079325340647440) (lf 7748542345840383574084) (lf 11289920815357025861650)) (node (lf 46734814781461) (lf 9298167937122211463254) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 108858899685446) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14563844233) (lf 10939433027) (lf 945857082320945188) (lf 14563844233)) (node (lf 32439015923739) (lf 8855301932278463594524) (lf 1099005860212736104) (lf 32439015923739)) (node (lf 138003542139083) (lf 105012755988492) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 666607514057605128) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 136352529055784) (lf 8117396146029278461990) (lf 221199)) (node (lf 565315) (lf 1117015860944044072) (lf 565315) (lf 565315)) (node (lf 942183) (lf 122607492284452) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 8117450172732132589576) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 666609713080860684) (lf 155655)) (node (lf 8191210140627507527822) (lf 927841589735833654) (lf 7969939287029645459494) (lf 8191210140627507527822)) (node (lf 15503843527) (lf 9298239972726016966702) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 127550328922148) (lf 1876069) (lf 1876069))) (node (node (lf 9731907717) (lf 3277113) (lf 8117477196528920117260) (lf 9731907717)) (node (lf 10994736881380318601250) (lf 1080983770423492698) (lf 909828287046959160) (lf 10994736881380318601250)) (node (lf 131405532717255) (lf 9298167925027583557696) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389533805) (lf 1099000916973879352) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 3211625) (lf 9002902902068126203924) (lf 12013723795)) (node (lf 134152768077972) (lf 8265069165716397735952) (lf 1098986069003436100) (lf 134152768077972)) (node (lf 103367511432038939215151126) (lf 120959097626716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1004421478253002834) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 1080971122617221136) (lf 1044942872669356068) (lf 12550627475)) (node (lf 1423205656265465914) (lf 8855446047466539712540) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321749) (lf 972854491702034444) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419804) (lf 74774038741000) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335443) (lf 3457291) (lf 891789696731217932) (lf 1335443)) (node (lf 15101075617) (lf 963877535123947578) (lf 7231970447087142141994) (lf 15101075617)) (node (lf 14564237449) (lf 1080963973643927606) (lf 14564237449) (lf 14564237449)) (node (lf 7449944167) (lf 1004410480183771174) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3260741) (lf 747678904554389524) (lf 13624270987)) (node (lf 25841409253391) (lf 6862891436130552741904) (lf 7305793462074738245692) (lf 25841409253391)) (node (lf 925713) (lf 9150566958536455831630) (lf 925713) (lf 925713)) (node (lf 16040714415) (lf 909834883244310596) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537312389) (lf 3195253) (lf 1044916484659019796) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 8855446040869469945872) (lf 9002956974950468698186) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 846751503112175624) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528305946681) (lf 1098997069152944216) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127537679366701088780) (lf 89620667334684) (lf 118754504278052) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 1008908577555300392) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135030266232520860) (lf 860280997248581652) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609204125884) (lf 8560054936911655288840) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 6936741460621285212172) (lf 10000375941)) (node (lf 25841275035655) (lf 1080969474624847936) (lf 7453367409167124955186) (lf 25841275035655)) (node (lf 129206509461643) (lf 8265069188806141919290) (lf 129206509461643) (lf 129206509461643)) (node (lf 9076870068535266164902) (lf 1098983323579875366) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154255887) (lf 3293523) (lf 747678909252026388) (lf 3154255887)) (node (lf 1974447) (lf 1080943082922639376) (lf 8560235109484052758588) (lf 1974447)) (node (lf 981902380672499858) (lf 1080987063388209236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332403) (lf 122608700719172) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642887) (lf 3416479) (lf 972870983906312228) (lf 14429642887)) (node (lf 12953526455) (lf 819740899725983772) (lf 9003002015344788996178) (lf 12953526455)) (node (lf 1843417) (lf 990866691188293640) (lf 1843417) (lf 1843417)) (node (lf 141303956185305) (lf 630578717038575624) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121508719730837) (lf 105557613084712) (lf 765703203366191142) (lf 121508719730837)) (node (lf 70922862567481) (lf 117653516222504) (lf 70922862567481) (lf 70922862567481)) (node (lf 141302345474265) (lf 1044916484390510612) (lf 141302345474265) (lf 141302345474265)) (node (lf 2056439) (lf 7231970428395444469768) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 8560136003903971360780) (lf 11208351879)) (node (lf 57727112241189) (lf 123156241842260) (lf 8560136028093227171896) (lf 57727112241189)) (node (lf 7315480589) (lf 7896134310629814681664) (lf 7315480589) (lf 7315480589)) (node (lf 16712081641) (lf 1044940128856637490) (lf 16712081641) (lf 16712081641))) (node (node (lf 10035172900632860393480) (lf 3539291) (lf 7748479269057321205780) (lf 10035172900632860393480)) (node (lf 12550824083) (lf 837748701165731856) (lf 909834884116725828) (lf 12550824083)) (node (lf 51133264076821) (lf 8855446081551400173658) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724936103172250681444) (lf 1004418179181199434) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14564139169) (lf 89619861667856) (lf 101162317971492) (lf 14564139169)) (node (lf 138001394393259) (lf 8265069172313467502620) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675210) (lf 1004393985764278284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 7748299118475156291592) (lf 16980598971) (lf 16980598971))) (node (node (lf 778255) (lf 819750800632234030) (lf 7231970444888118886438) (lf 778255)) (node (lf 1614019) (lf 1135043453861691432) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 103360468844580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 8117477194329896861704) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 7231790286609372577804) (lf 1106053)) (node (lf 6509830173) (lf 981884785264377910) (lf 9002983976757023670310) (lf 6509830173)) (node (lf 15503777927) (lf 8855274924974350483510) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 14966161444) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3277117) (lf 8560235083095773691916) (lf 1138699)) (node (lf 11745452171) (lf 1080987068958376032) (lf 945857084065988664) (lf 11745452171)) (node (lf 999912930287337614) (lf 963883575726997582) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 909830485197799484) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161436819) (lf 3178861) (lf 9002920916466635718676) (lf 14161436819)) (node (lf 31339772796967) (lf 963849490866536464) (lf 8117513257211776352326) (lf 31339772796967)) (node (lf 119311441748119) (lf 1004379691844468744) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 115461539594322) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 89620666974236) (lf 108858899480612) (lf 14698373275)) (node (lf 139101174472891) (lf 9298275991627431346204) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321693) (lf 1044940126306500620) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245789) (lf 6936723444023752441864) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 872488965) (lf 3457297) (lf 1044912086343516172) (lf 872488965)) (node (lf 352291) (lf 1080966176089964602) (lf 9002857878166480322602) (lf 352291)) (node (lf 118760544960648) (lf 8265105215404137693238) (lf 118760544960648) (lf 118760544960648)) (node (lf 7986798631) (lf 1004413778718703654) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3211591) (lf 972858889278357524) (lf 1155085)) (node (lf 11142328850567594852366) (lf 8264843985735028801552) (lf 8117450201319434911804) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 9298167932724164952142) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584194665) (lf 1004418178778546244) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237015) (lf 3252619) (lf 828753594659684388) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9298239956233342550032) (lf 8560280153176907939914) (lf 9076653868811560468630)) (node (lf 12691900407449987498068) (lf 1004410478170505224) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955258445950943288) (lf 120953527591004) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736230924) (lf 1008895937198424092) (lf 1098999263142838308) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 105558753935400) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 1004410478975811604) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 8560090965708674318344) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1105927) (lf 3227941) (lf 9002812825677532119052) (lf 1105927)) (node (lf 56628003266567) (lf 113262784577614) (lf 9002893911361545863218) (lf 56628003266567)) (node (lf 1053955576127045770) (lf 1080966172667183162) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642281) (lf 1004410480452206634) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956875) (lf 3408215) (lf 9002776801278559600660) (lf 9731956875)) (node (lf 16174817425) (lf 783705505637187600) (lf 8560280145480326545468) (lf 16174817425)) (node (lf 51133264076883) (lf 1135039055815114836) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662547) (lf 909835982755938374) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563860629) (lf 3359103) (lf 846774590507466788) (lf 14563860629)) (node (lf 16711688377) (lf 7600896313666168111132) (lf 990910672525819992) (lf 16711688377)) (node (lf 51133398278219) (lf 74774039224328) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 6936606350433440595976) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414157133615939732) (lf 13086916648) (lf 7231925408891845099558) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 138546787287080) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1013431976714764448) (lf 1098983322371915796) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2023663) (lf 8117414143935113560072) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 7748515293456293724172) (lf 13356032135)) (node (lf 31338833158153) (lf 136352529055828) (lf 7748515317645549535288) (lf 31338833158153)) (node (lf 893021) (lf 9298086860234290741312) (lf 893021) (lf 893021)) (node (lf 7315742763) (lf 1099000916571226162) (lf 7315742763) (lf 7315742763))) (node (node (lf 720655664502898824) (lf 3440993) (lf 846758101054357524) (lf 720655664502898824)) (node (lf 12685090995) (lf 9150422809263519252496) (lf 8560235113882099269700) (lf 12685090995)) (node (lf 64327672045637) (lf 9298240000213807661152) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250566740) (lf 990902975072010314) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 972878685320429716) (lf 878304191582781456) (lf 909830483788398628) (lf 972878685320429716)) (node (lf 138001260044443) (lf 963856087936303132) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956382669815962) (lf 1004403881369075724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 9002677715489687502856) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 95668451049518) (lf 8560136018197622521894) (lf 1319055)) (node (lf 1613893) (lf 864786791604420654) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 122608700391460) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 8117513223126915891208) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8559955859918876213260) (lf 1597573)) (node (lf 1319069) (lf 1080963977066709046) (lf 9003056034351061729318) (lf 1319069)) (node (lf 8486466157489704943750) (lf 8265006136212335362102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 860285396503117862) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885902347) (lf 3408193) (lf 8560262104693537964044) (lf 2885902347)) (node (lf 15771984011) (lf 1135030259721961539) (lf 972878681830260792) (lf 15771984011)) (node (lf 794703) (lf 1117005965339295822) (lf 794703) (lf 794703)) (node (lf 16175194347) (lf 972880879981101116) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981046450943836164) (lf 3309933) (lf 945837292856688660) (lf 10182981046450943836164)) (node (lf 65424633258023) (lf 1116971880478834704) (lf 9003002008747719229510) (lf 65424633258023)) (node (lf 118211661586583) (lf 860278797419986952) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 1098993765584724050) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 878297595318222876) (lf 1044946171204288548) (lf 18143888187405)) (node (lf 12685107357) (lf 837769590141796392) (lf 12685107357) (lf 12685107357)) (node (lf 68725718556701) (lf 76973062479884) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 8117315064743311228936) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 6567788564747913576460) (lf 1409392645)) (node (lf 1466531) (lf 1135014320964337722) (lf 8560172049193664806954) (lf 1466531)) (node (lf 127557845942408) (lf 9298167919530025418806) (lf 127557845942408) (lf 127557845942408)) (node (lf 16577798375) (lf 972868785353195558) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940491) (lf 3342663) (lf 1098959680723779604) (lf 9731940491)) (node (lf 16040452267) (lf 819734300642836496) (lf 8117459208518689669180) (lf 16040452267)) (node (lf 102157552558725185994768402) (lf 981902372551442516) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952553) (lf 1004421477313478724) (lf 17248952553) (lf 17248952553))) (node (node (lf 10256777044238822162438) (lf 3449251) (lf 972868784883023908) (lf 10256777044238822162438)) (node (lf 66524279136297) (lf 864776894657396764) (lf 9003056054142271029322) (lf 66524279136297)) (node (lf 1549304248956297300) (lf 909832137216704520) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 113643749955257345633878072) (lf 127550597431391) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506572230797) (lf 1116982328255512604) (lf 6567806593440074252326) (lf 121506572230797)) (node (lf 516151) (lf 1080969471201902632) (lf 516151) (lf 516151)) (node (lf 778319) (lf 1004413777510744084) (lf 778319) (lf 778319)) (node (lf 974943) (lf 7231952413996934955016) (lf 974943) (lf 974943)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 7748461250260765179916) (lf 4764803079)) (node (lf 127005875364007) (lf 1008919579315667022) (lf 9002983983354093436978) (lf 127005875364007)) (node (lf 761931) (lf 8265105217603160948794) (lf 761931) (lf 761931)) (node (lf 13282196226605860044840) (lf 105014769844266) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11745222795) (lf 3211609) (lf 7748461254658811691028) (lf 11745222795)) (node (lf 63225878470707) (lf 6863008529720864587792) (lf 7453376426261984362564) (lf 63225878470707)) (node (lf 51132995625029) (lf 9150566962934502342742) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 1004421477447696454) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805747849) (lf 3539327) (lf 1098976173398310948) (lf 10805747849)) (node (lf 33539064487979) (lf 8855274910680699322396) (lf 1098997064119713880) (lf 33539064487979)) (node (lf 104576584825607806998102042) (lf 1099000913752653832) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854496202495295672) (lf 7969624018563054534664) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270363) (lf 123156241842216) (lf 9002812839971183280166) (lf 270363)) (node (lf 12953526433) (lf 1117010363385823272) (lf 12953526433) (lf 12953526433)) (node (lf 843877) (lf 122606686879780) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 7305793433487435923464) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1188959098322862084) (lf 3227955) (lf 882782500026875916) (lf 1188959098322862084)) (node (lf 10920724715757726105608) (lf 1008923975214694486) (lf 882806689282687032) (lf 10920724715757726105608)) (node (lf 6241689613) (lf 1116998268757901376) (lf 6241689613) (lf 6241689613)) (node (lf 16040943819) (lf 1004411580903374904) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 3162467) (lf 7969876226739257507860) (lf 5570207763)) (node (lf 16443220147) (lf 7896071233846752313360) (lf 8560262135479863541828) (lf 16443220147)) (node (lf 102762974726248130400632900) (lf 105013293342740) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980582645) (lf 1044957722653294666) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 927848735286345744) (lf 1044938474622779428) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1116978477548601372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057755) (lf 1004410478438940684) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019261) (lf 828737101985251336) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269903) (lf 1008913530592428078) (lf 7748515307749944885286) (lf 1269903)) (node (lf 125357547602052) (lf 8265069182209072152622) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892547) (lf 122609103093796) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 972852293551194120) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 90117) (lf 17248952513) (lf 1044909887589253128) (lf 90117)) (node (lf 1826967) (lf 1135014320159031342) (lf 891803992932794406) (lf 1826967)) (node (lf 12027736546106338197510) (lf 8265123225404600696878) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990851) (lf 120952655151140) (lf 1990851) (lf 1990851))) (node (node (lf 9731907719) (lf 3424567) (lf 891789699281633292) (lf 9731907719)) (node (lf 32438747488267) (lf 1135024764781297750) (lf 9002902921859335503928) (lf 32438747488267)) (node (lf 7449731143) (lf 8265123235300205346880) (lf 7449731143) (lf 7449731143)) (node (lf 1126030764498567338) (lf 105015709368376) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10403094675) (lf 3342691) (lf 7748524305053594992660) (lf 10403094675)) (node (lf 16443220117) (lf 927820693713305616) (lf 9003002007648207601732) (lf 16443220117)) (node (lf 65426781003847) (lf 105015977697340) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 1099000918181838922) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 1008895936393117712) (lf 945863679390810148) (lf 10537361547)) (node (lf 68723570860061) (lf 9150548916650155622428) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369947) (lf 1004413776973873164) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 972852292208590856) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1204363) (lf 3211529) (lf 828739301008506892) (lf 1204363)) (node (lf 1581217) (lf 927843788759089210) (lf 7231952432688632627242) (lf 1581217)) (node (lf 14564253833) (lf 9150512902146787754038) (lf 14564253833) (lf 14564253833)) (node (lf 16443547845) (lf 846767995786592294) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3547567) (lf 1044912086612508684) (lf 11476770955)) (node (lf 1548429) (lf 1135039060579942512) (lf 1044936275868319800) (lf 1548429)) (node (lf 7583948817) (lf 9150548944137946316878) (lf 7583948817) (lf 7583948817)) (node (lf 16040943791) (lf 891820484734795844) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 3482023) (lf 9002983966861419020308) (lf 10537312403)) (node (lf 101717107859607) (lf 9298122862643030704144) (lf 8117513259410799607882) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 860288693024784392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440295481) (lf 118760074477656) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51131384569877) (lf 864776894858919964) (lf 115455969345572) (lf 51131384569877)) (node (lf 16980123837) (lf 1135007169977434152) (lf 16980123837) (lf 16980123837)) (node (lf 139103322218653) (lf 81370236092436) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 7231889363602151653384) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 8560036924712169029644) (lf 9463472261)) (node (lf 1315106069256880132) (lf 981890282822516800) (lf 1044928579286925354) (lf 1315106069256880132)) (node (lf 58829174300683) (lf 8855301948771138011194) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577781959) (lf 1044926379995160614) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246853) (lf 3162451) (lf 7969741118750436147220) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 963849490866176016) (lf 9002920938456868274236) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 1008926169741606996) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 1044957722250641476) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 3219847) (lf 828755793682972708) (lf 12282159251)) (node (lf 12953526455) (lf 1134992876326158364) (lf 9002984000946279481426) (lf 12953526455)) (node (lf 1777879) (lf 1004418174752014344) (lf 1777879) (lf 1777879)) (node (lf 136905641238745) (lf 134148204101727) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121506840682637) (lf 102265520603176) (lf 7748398214159633039398) (lf 121506840682637)) (node (lf 1564847) (lf 1008919572671741992) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 990896931314827284) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 8560117987306438590472) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 9002839847275296391180) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 117660831105108) (lf 7231970454783723536440) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 9298239979323086733370) (lf 5033730061) (lf 5033730061)) (node (lf 136905372803301) (lf 891817741525762098) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7600842263877932630150) (lf 3391835) (lf 7231970434992514236436) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 9150404794865009737744) (lf 7969903274725300846660) (lf 12550856883)) (node (lf 64327135158293) (lf 9150666042126304673878) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159701) (lf 122608834936902) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14564139157) (lf 123156241842243) (lf 972878680487821348) (lf 14564139157)) (node (lf 67623924949035) (lf 9150449837458353291292) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733373595) (lf 76972189581324) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 6124985639985762959368) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 138549404860456) (lf 8560118003799113007142) (lf 778267)) (node (lf 581699) (lf 1135030259721961512) (lf 581699) (lf 581699)) (node (lf 942187) (lf 105015708942372) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 8560172030501967134728) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 6124985642184786214924) (lf 155659)) (node (lf 1318945) (lf 927848737836482614) (lf 9002956955159259398182) (lf 1318945)) (node (lf 13893165191) (lf 7084387493895012302902) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 7248273444) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907717) (lf 3359035) (lf 8560199054298754662412) (lf 9731907717)) (node (lf 10994736874783047434250) (lf 1135026963804553306) (lf 9002920936257845018680) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 9150666030031676768320) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408036) (lf 882810542942093372) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161207443) (lf 3260777) (lf 7969903248337021779988) (lf 14161207443)) (node (lf 134153036513428) (lf 8855364976076177129488) (lf 7748542346939895201862) (lf 134153036513428)) (node (lf 103367511432038389123694614) (lf 12818677855) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130803) (lf 990907373118521426) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 1116982327450206224) (lf 107759387836452) (lf 14698111123)) (node (lf 1423205656064114716) (lf 9150593952646429409308) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725987057749) (lf 1004421473555382284) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 1098953083654012936) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597587) (lf 3244301) (lf 909804095509135372) (lf 1597587)) (node (lf 1335331) (lf 981891933633462330) (lf 7969840210036866383914) (lf 1335331)) (node (lf 15637979273) (lf 1116992771199762486) (lf 15637979273) (lf 15637979273)) (node (lf 7986815079) (lf 891817740720455718) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476885643) (lf 3293509) (lf 846758097832935444) (lf 11476885643)) (node (lf 61026049810471) (lf 7084252365015470014480) (lf 7453367414664683094076) (lf 61026049810471)) (node (lf 7584096273) (lf 9298140911126400680014) (lf 7584096273) (lf 7584096273)) (node (lf 8855513644349823500462) (lf 1004413780731969604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286293) (lf 3277173) (lf 9003056024455457079316) (lf 1286293)) (node (lf 9076653869361651925158) (lf 9150593946049359642640) (lf 8117540281008563880010) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 1004406080123928584) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926621024313) (lf 1098997064119607384) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 85837127663781805736280084) (lf 107212853379100) (lf 1098997064119549988) (lf 85837127663781805736280084)) (node (lf 1548445) (lf 1080966172666970152) (lf 1548445) (lf 1548445)) (node (lf 1135030266232520860) (lf 1004403881905946644) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056891) (lf 6936777487219280986120) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 7969759128750899150860) (lf 13221601413)) (node (lf 56628540153895) (lf 1080971125838446656) (lf 7969876243231931924530) (lf 56628540153895)) (node (lf 129207314768011) (lf 8855364999165921312826) (lf 129207314768011) (lf 129207314768011)) (node (lf 1908841) (lf 1098969576328912934) (lf 1908841) (lf 1908841))) (node (node (lf 3154239499) (lf 3342675) (lf 9002758786880050085908) (lf 3154239499)) (node (lf 1581201) (lf 1116971880478474256) (lf 9002956967253887303740) (lf 1581201)) (node (lf 1089988771729391762) (lf 1117015860944044116) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 1098986074036666436) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 3441021) (lf 1044928579017981988) (lf 14429905047)) (node (lf 136902151184567) (lf 8264961085922410414108) (lf 9003056058540317540434) (lf 136902151184567)) (node (lf 16711950553) (lf 1004423672310235144) (lf 16711950553) (lf 16711950553)) (node (lf 141303956185273) (lf 6124949611188743929864) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730829) (lf 107215269134376) (lf 9002776811174164250662) (lf 121508719730829)) (node (lf 11806208975238779568160) (lf 123151745450024) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890961569) (lf 105013293449236) (lf 123709890961569) (lf 123709890961569)) (node (lf 2056431) (lf 7453331357280361742344) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355835527) (lf 3260715) (lf 846753703007846412) (lf 13355835527)) (node (lf 31338833174537) (lf 123158389325908) (lf 846777892263657528) (lf 31338833174537)) (node (lf 761925) (lf 8265069192104676802624) (lf 761925) (lf 761925)) (node (lf 1117024664621465828) (lf 105015306715186) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956877) (lf 3318163) (lf 7969840197942238478356) (lf 9731956877)) (node (lf 16308986035) (lf 7896044212248988041232) (lf 9002920942854914785348) (lf 16308986035)) (node (lf 64327403610181) (lf 9150593986731289870426) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936103172250681428) (lf 972888583004946506) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14564139145) (lf 783715955024183312) (lf 1098979471933243428) (lf 14564139145)) (node (lf 102816351084699) (lf 8855364982673246896156) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 860280996711710732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 7969660047360073564168) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 837765199141748782) (lf 7305757421183091310630) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 819750795330633774) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 122608163455012) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 8560199052099731406856) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 7453151215494289850380) (lf 1138821)) (node (lf 4362346513) (lf 981891933365026870) (lf 8560280133385698639910) (lf 4362346513)) (node (lf 127008023109831) (lf 7600923349557583544374) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 134148203995172) (lf 7852630117) (lf 7852630117))) (node (node (lf 1812045835) (lf 3326269) (lf 945832894810177548) (lf 1812045835)) (node (lf 15772016811) (lf 1117015863829921888) (lf 9002956965054864048184) (lf 15772016811)) (node (lf 1071978770998050958) (lf 981897974504915022) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 945860937725395004) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 7969939277134040809492) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 981863889644453904) (lf 9002956972751445442630) (lf 31339772698647)) (node (lf 135804250415303) (lf 105012487553032) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 115455969452114) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 85766403588124) (lf 1098987168514752548) (lf 8043618171440365453450)) (node (lf 1548475) (lf 864786790262095912) (lf 1548475) (lf 1548475)) (node (lf 68725987057693) (lf 1044912086343999500) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 7231871349203642138632) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 76973061996556) (lf 1409359877)) (node (lf 417827) (lf 1116994973108994106) (lf 7453367404769078444074) (lf 417827)) (node (lf 127556637982856) (lf 8265123229802647207990) (lf 127556637982856) (lf 127556637982856)) (node (lf 6912794663) (lf 945860936248999974) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559947) (lf 3227975) (lf 990873288056274964) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 8855139796094808195088) (lf 8560172059089269456956) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 9150666037728258162766) (lf 63227757764691) (lf 63227757764691)) (node (lf 8657969257) (lf 972885277557686335) (lf 8657969257) (lf 8657969257))) (node (node (lf 3691175943) (lf 3375481) (lf 846767993437601828) (lf 3691175943)) (node (lf 1515577) (lf 9298275985030361579536) (lf 990902975944425546) (lf 1515577)) (node (lf 1549291054346977364) (lf 891817738707189768) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 113643749955258445950812216) (lf 122610311331932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86322065875085) (lf 1008913529384468508) (lf 127550597431332) (lf 86322065875085)) (node (lf 1564735) (lf 963875879145439272) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 801715507710803976) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 7231952416195958210572) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 963883583041880142) (lf 9002902918560800620594) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 1116994970223018042) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282196226605860044900) (lf 1004411579963850794) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731956871) (lf 3424599) (lf 9002812830075578630164) (lf 9731956871)) (node (lf 131954281660560) (lf 8264925050528321617936) (lf 990895279363031100) (lf 131954281660560)) (node (lf 48933972369477) (lf 1135043453861691476) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 1004413780866187334) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416376969) (lf 3383707) (lf 882803388063301668) (lf 12416376969)) (node (lf 2039993) (lf 837755298235498524) (lf 9003002018643323879512) (lf 2039993)) (node (lf 104576584825608357357961290) (lf 122604674187272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302812229816) (lf 7231754255613330292744) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117414157133615939724) (lf 117660831105064) (lf 7453286337776762372134) (lf 8117414157133615939724)) (node (lf 11806492703664705568800) (lf 981902372551442472) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9445746397716005191840) (lf 1098959680724262932) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023647) (lf 8560136001704948105224) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 7969876222341210996748) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 138549404860500) (lf 7969876246530466807864) (lf 57728185999397)) (node (lf 761869) (lf 963875879145603136) (lf 761869) (lf 761869)) (node (lf 7449960491) (lf 882810542673657912) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 3490145) (lf 9002857866071852417044) (lf 1204243)) (node (lf 12416606357) (lf 9297996761853464100880) (lf 945863681135755332) (lf 12416606357)) (node (lf 51132995510293) (lf 9298276029010826690656) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028083) (lf 1004423676739420234) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 972878684649324680) (lf 864780748316999696) (lf 945859281344233508) (lf 972878684649324680)) (node (lf 7010609527555859234970) (lf 981870486714220572) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 846753702135431180) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 747672307484622856) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 107214061338670) (lf 846767996659007526) (lf 1564833)) (node (lf 6778691653) (lf 8043645202929371578414) (lf 6778691653) (lf 6778691653)) (node (lf 1876131) (lf 122608834625572) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 8560235080896750436360) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 666609717912698892) (lf 1138823)) (node (lf 10805813393) (lf 1116992774085738550) (lf 1098969576329019430) (lf 10805813393)) (node (lf 14564253893) (lf 9150449851752004452406) (lf 14564253893) (lf 14564253893)) (node (lf 7852564517) (lf 1004400584578973734) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3440961) (lf 972854492574449676) (lf 5033517067)) (node (lf 102816082649227) (lf 1135030264486920288) (lf 9002983986652628320312) (lf 102816082649227)) (node (lf 925775) (lf 1135020364117213262) (lf 925775) (lf 925775)) (node (lf 16175194343) (lf 990895278490615868) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243039678521843730) (lf 3342701) (lf 9002956945263654748180) (lf 1243039678521843730)) (node (lf 93696104730989123407855638) (lf 1134986279256752144) (lf 1044943972449714246) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1004393985495842824) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 1099000918718709842) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537319477269) (lf 819744752848519196) (lf 111057922768932) (lf 33537319477269)) (node (lf 16980091067) (lf 864791188308672552) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 122604942622732) (lf 8389369885) (lf 8389369885)) (node (lf 141304224522429) (lf 8560036922513145774088) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483134469) (lf 3326229) (lf 6789149493632830849036) (lf 2483134469)) (node (lf 1315073083908046852) (lf 927847087293972544) (lf 882798992701292586) (lf 1315073083908046852)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1004421475300212774) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246859) (lf 3211601) (lf 6936723450620822208532) (lf 10537246859)) (node (lf 11745419407) (lf 837748699420753936) (lf 8560181066288524214332) (lf 11745419407)) (node (lf 102158438002440724053245970) (lf 1008923970718318676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541480) (lf 990899682979577924) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1237139) (lf 3473785) (lf 990883183660941348) (lf 1237139)) (node (lf 66524816023593) (lf 85767544438812) (lf 1098989367538319434) (lf 66524816023593)) (node (lf 15101272279) (lf 909801897895477256) (lf 15101272279) (lf 15101272279)) (node (lf 136905775554793) (lf 127558314983528) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730843) (lf 1134996726765027356) (lf 6789167522324991524902) (lf 121508719730843)) (node (lf 516143) (lf 1116998268757737512) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 945860935041040404) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 7453313342881852227592) (lf 909407) (lf 909407)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 7969822179145682452492) (lf 2617434119)) (node (lf 819750800901554310) (lf 1080977171206242382) (lf 9003001997752602951730) (lf 819750800901554310)) (node (lf 893003) (lf 9150566947541339553850) (lf 893003) (lf 893003)) (node (lf 13282196226605860028456) (lf 860288695843356722) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13892706443) (lf 3277145) (lf 7969822183543728963604) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 7084369458605781860368) (lf 7969885260326791331908) (lf 11289668611578869858322)) (node (lf 64327672045651) (lf 9298140915524447191126) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 1004423676470984774) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416458901) (lf 95668450910254) (lf 846777889042399268) (lf 12416458901)) (node (lf 67624059232307) (lf 9150422815860589019164) (lf 1044956067077619804) (lf 67624059232307)) (node (lf 121510733439179) (lf 860268902083624972) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 8117197971152999383048) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 123158389325864) (lf 6936804525309719674918) (lf 270359)) (node (lf 17248559289) (lf 1008926169741606952) (lf 17248559289) (lf 17248559289)) (node (lf 876645) (lf 105014769303588) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 7453367386077380771848) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9740061023700435124228) (lf 3277107) (lf 9002893890470824935436) (lf 9740061023700435124228)) (node (lf 10920940896786378440740) (lf 1008923977362178134) (lf 9002893914660080746552) (lf 10920940896786378440740)) (node (lf 7315431437) (lf 1135012667535818816) (lf 7315431437) (lf 7315431437)) (node (lf 16040943787) (lf 1004418177973239864) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422740499) (lf 3195235) (lf 8117450179329202356244) (lf 3422740499)) (node (lf 16443138197) (lf 8265006115321614434320) (lf 972885278900027460) (lf 16443138197)) (node (lf 102762974726248130400518164) (lf 105014501302310) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712114405) (lf 111063493083210) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959660571) (lf 107212048072720) (lf 103361341259812) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 1134992876326518812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555816989) (lf 891817738975625228) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558125) (lf 846751500763168776) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564827) (lf 1080959579020197934) (lf 7969876236634862157862) (lf 1564827)) (node (lf 1630279) (lf 9298086850338686091310) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 115455096930340) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 9002983960264349253640) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 155653) (lf 17248821441) (lf 9003056017858387312648) (lf 155653)) (node (lf 1564815) (lf 837769597188259894) (lf 7748542329347709157414) (lf 1564815)) (node (lf 12027736550504384708614) (lf 8855446057362144362542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 122610311200804) (lf 1990819) (lf 1990819))) (node (node (lf 9731907719) (lf 3473719) (lf 7748542315054057996300) (lf 9731907719)) (node (lf 58827831894059) (lf 1135024766928781398) (lf 7969903268128231079992) (lf 58827831894059)) (node (lf 61028197556295) (lf 8855446067257749012544) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930667) (lf 122607895412792) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013707411) (lf 3539303) (lf 7969885233938512265236) (lf 12013707411)) (node (lf 103366442500244) (lf 7896134284241535614992) (lf 1044942872938086468) (lf 103366442500244)) (node (lf 47834326425623) (lf 107764958093380) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 972892981051457618) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 1008913528579162128) (lf 972885277557686308) (lf 12550643867)) (node (lf 68723839311901) (lf 8265123215508996046876) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241869853) (lf 1004418175020449804) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 990866690986508296) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1335435) (lf 3293449) (lf 846753699786424332) (lf 1335435)) (node (lf 1843361) (lf 927848738104918074) (lf 7969822195638356869162) (lf 1843361)) (node (lf 15637995657) (lf 9298086854736732602422) (lf 15637995657) (lf 15637995657)) (node (lf 134155989721284) (lf 882810541465698342) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 13624254603) (lf 3178821) (lf 9003056020057410568204) (lf 13624254603)) (node (lf 12617859212) (lf 1135043456478969976) (lf 9003056044246666379320) (lf 12617859212)) (node (lf 925793) (lf 9298122896727891165262) (lf 925793) (lf 925793)) (node (lf 16040911055) (lf 1004411581708681284) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220755) (lf 3539313) (lf 8560280123490093989908) (lf 1220755)) (node (lf 135802102669479) (lf 8265123208911926280208) (lf 8560235117180634153034) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 1004403881100640264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 118754504335448) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 51131384569869) (lf 927831143905607708) (lf 1098993765584617508) (lf 51131384569869)) (node (lf 12953559197) (lf 864793387331960872) (lf 12953559197) (lf 12953559197)) (node (lf 138553499295962) (lf 860278798225293332) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153060609606779068) (lf 7969759126551875895304) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 747674511205515276) (lf 10000343173)) (node (lf 1368103) (lf 1008911880586788928) (lf 7969822200036403380274) (lf 1368103)) (node (lf 129207314800843) (lf 9150449853951027707962) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 105014501408806) (lf 16577781927) (lf 16577781927))) (node (node (lf 702640716170477700) (lf 3195219) (lf 8117315071340380995604) (lf 702640716170477700)) (node (lf 1581231) (lf 981863889644093456) (lf 7969939299124273365052) (lf 1581231)) (node (lf 133605361344659) (lf 1080983764853276756) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679219) (lf 107764958199876) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642899) (lf 3375485) (lf 846770192460890148) (lf 14429642899)) (node (lf 1515703) (lf 7084333436405832597532) (lf 8560280157574954451026) (lf 1515703)) (node (lf 16711885015) (lf 972852292678778888) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238713) (lf 134155384815724) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719763613) (lf 107214866432040) (lf 8117333095634495160358) (lf 121508719763613)) (node (lf 1581121) (lf 1080977167783411752) (lf 1581121) (lf 1581121)) (node (lf 6510321753) (lf 990873288258060308) (lf 6510321753) (lf 6510321753)) (node (lf 2105567) (lf 828737105475076104) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208302727) (lf 3506473) (lf 7305757406889440149516) (lf 11208302727)) (node (lf 31338833174565) (lf 119857706909780) (lf 7969840217733447778360) (lf 31338833174565)) (node (lf 7315628107) (lf 9298276008120105762874) (lf 7315628107) (lf 7315628107)) (node (lf 16175145189) (lf 1004411580500721714) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187857) (lf 3440987) (lf 7305757411287486660628) (lf 1187857)) (node (lf 12282388627) (lf 7084387473004291375120) (lf 8117477227315245695044) (lf 12282388627)) (node (lf 51133264076869) (lf 9298239994716249522262) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867109) (lf 1098987168514957382) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12416458889) (lf 734172510832263184) (lf 990893079265738788) (lf 12416458889)) (node (lf 94905178124558541550665754) (lf 927827290783072284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 122604942032908) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 6936642379230459625480) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 138546787147816) (lf 828753598149492774) (lf 188431)) (node (lf 614467) (lf 1117024657037197352) (lf 614467) (lf 614467)) (node (lf 942147) (lf 122607894986788) (lf 942147) (lf 942147)) (node (lf 8658067521) (lf 882780301003620360) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 548883) (lf 3195139) (lf 6789068428839538032652) (lf 548883)) (node (lf 2214830097) (lf 107214598209590) (lf 8560262118987189125158) (lf 2214830097)) (node (lf 15503909063) (lf 837769591886659638) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 12818677796) (lf 7852597349) (lf 7852597349))) (node (node (lf 1122437) (lf 3391803) (lf 909804097791148044) (lf 1122437)) (node (lf 10994736881380117200906) (lf 1135026965952036954) (lf 7969939296925250109496) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 9298239982621621616704) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 882808887433527356) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 3309929) (lf 8560199058696801173524) (lf 12013756563)) (node (lf 134153036562580) (lf 9150512881256066826256) (lf 909835983628353606) (lf 134153036562580)) (node (lf 119311441748167) (lf 860264503768612872) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 1044950575089516626) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 1116999919636250640) (lf 1098986069003108388) (lf 12550627467)) (node (lf 1423205656265465884) (lf 9298167905236374257692) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 53332555767837) (lf 990868890211549196) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 6272640657369000624136) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 972854491231846412) (lf 7158066364012550996100)) (node (lf 303139) (lf 1008908582051905594) (lf 8117414162626811232298) (lf 303139)) (node (lf 15638143113) (lf 1135007169977679926) (lf 15638143113) (lf 15638143113)) (node (lf 7047274567) (lf 1004411579695415334) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624369291) (lf 3342661) (lf 882786895388770324) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 7600761199080276983824) (lf 7748515319844572790844) (lf 11142112669538808283150)) (node (lf 1513271053890732048) (lf 8855446074954330406990) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 1974385) (lf 945863686705791044) (lf 1974385) (lf 1974385))) (node (node (lf 1220741) (lf 3309941) (lf 1098959680724369428) (lf 1220741)) (node (lf 9076653869361651925142) (lf 9298167898639304491024) (lf 8560262138778398425162) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 882810539452432392) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 1044956066809110620) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663781805736280076) (lf 963877533110681628) (lf 1044956066809085988) (lf 85837127663781805736280076)) (node (lf 2072765) (lf 1116994970222805032) (lf 2072765) (lf 2072765)) (node (lf 138553297944732) (lf 882810540257738772) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056887) (lf 7231925392399170682888) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 8560054939110678544396) (lf 13221666949)) (node (lf 30239724199943) (lf 1116998271643877440) (lf 8117450195821876772914) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 9298086856935755857978) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500754985) (lf 1099000915765919782) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3154239495) (lf 3424597) (lf 6936741465019331723284) (lf 3154239495)) (node (lf 1974465) (lf 1134986279256391696) (lf 8560262131081817030716) (lf 1974465)) (node (lf 1089990970752647314) (lf 1135030259721961556) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 1098986069003329604) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659209) (lf 3506557) (lf 93465736462372) (lf 10134659209)) (node (lf 16711622839) (lf 9150404801462079504412) (lf 1098993765584830546) (lf 16711622839)) (node (lf 2040025) (lf 1044909887320743944) (lf 2040025) (lf 2040025)) (node (lf 136904835801273) (lf 6272523563778688778248) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6936696433977169445004) (lf 113262784528424) (lf 6789203551122010554406) (lf 6936696433977169445004)) (node (lf 11806492703664705601592) (lf 131948912214056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 141302345474209) (lf 81371108990996) (lf 141302345474209) (lf 141302345474209)) (node (lf 2056415) (lf 7748479262460251439112) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 7305793435686459179020) (lf 11208417415)) (node (lf 57728185999399) (lf 131954482479188) (lf 9002857885863061717048) (lf 57728185999399)) (node (lf 892997) (lf 8855365002464456196160) (lf 892997) (lf 892997)) (node (lf 1925227) (lf 122607492759602) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 3375457) (lf 8117414150532183326740) (lf 9731940489)) (node (lf 133603213598867) (lf 8043618164838932889616) (lf 7969939303522319876164) (lf 133603213598867)) (node (lf 48933972254741) (lf 9298167939321234718810) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724918087124272316500) (lf 972888576562495562) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 828750302433935496) (lf 819744752043212816) (lf 882808885621522468) (lf 828750302433935496)) (node (lf 138001260109995) (lf 9150512887853136592924) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 860285394758287372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 8559955857719852957704) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 864786796906020910) (lf 7969840207837843128358) (lf 1319067)) (node (lf 1663171) (lf 7084387489496965791790) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 107764957872164) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 909801898767892488) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 7748299120674179547148) (lf 1204357)) (node (lf 6509830161) (lf 1008906383028650038) (lf 9003001991155533185062) (lf 6509830161)) (node (lf 118211393151111) (lf 864791189650931766) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 134155384815652) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3350935) (lf 9002956940865608237068) (lf 2885787659)) (node (lf 12550758539) (lf 1117015865977405536) (lf 8117540271112959230008) (lf 12550758539)) (node (lf 1071978770998018190) (lf 1008919572671791182) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449927727) (lf 945859282216828988) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 3244397) (lf 8117513229723985657876) (lf 1220629)) (node (lf 65424767508519) (lf 1008885487811330064) (lf 9002983994349209714758) (lf 65424767508519)) (node (lf 119311441649815) (lf 74773166325768) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 122609640243282) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 107212853018652) (lf 972888576092618788) (lf 1286173)) (node (lf 12685107357) (lf 1008901980485435432) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 1044957718492545036) (lf 8389369941) (lf 8389369941)) (node (lf 139105067049149) (lf 7453232278088559411208) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 1098955282677268492) (lf 2483101701)) (node (lf 1368227) (lf 1135009371618508858) (lf 7969876238833885413418) (lf 1368227)) (node (lf 1044953874094915720) (lf 8855446061760190873654) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 108203214782563847118569510) (lf 1004418176765280294) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1946296333) (lf 3260743) (lf 1044916484390027284) (lf 1946296333)) (node (lf 11745452199) (lf 9150287701274697891856) (lf 882808888305942588) (lf 11745452199)) (node (lf 63228026183699) (lf 9298239990318203011150) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323242088) (lf 972885284470063172) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5838659591) (lf 3408249) (lf 882796790993436708) (lf 5838659591)) (node (lf 35737953558569) (lf 819740897712603164) (lf 9003002010946742485066) (lf 35737953558569)) (node (lf 1549304248486510676) (lf 891787499385962504) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 113643491687329514818043960) (lf 1098999263142862940) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121506572230805) (lf 1080953531236483100) (lf 1099005860212703268) (lf 121506572230805)) (node (lf 532543) (lf 981890277923356712) (lf 532543) (lf 532543)) (node (lf 778331) (lf 909832138022010900) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 9002812823478508863496) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 7305739392490930634764) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 981897981551394894) (lf 9002920932959310135346) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 1135009369000935482) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282160193960349040680) (lf 909820589593149482) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11745239183) (lf 3490135) (lf 7231952420594004721684) (lf 11745239183)) (node (lf 1466419) (lf 8855220860888101011472) (lf 1044938474891575356) (lf 1466419)) (node (lf 64327403610195) (lf 8265123247394833252438) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 1004418178912763974) (lf 16577880275) (lf 16577880275))) (node (node (lf 14563860617) (lf 3408255) (lf 972875381952888868) (lf 14563860617)) (node (lf 16711688377) (lf 8043618171436002656284) (lf 1044953868054364248) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 1098983321566609416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9187586568371679461560) (lf 7305541231908302716936) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8117414155484147122316) (lf 119857706909736) (lf 8117369124431514189862) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 1008923970718318632) (lf 12953559225) (lf 12953559225)) (node (lf 1153045214564941984) (lf 1099000914557960212) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023615) (lf 846751503984590856) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1122313) (lf 3522863) (lf 8117450174931155845132) (lf 1122313)) (node (lf 57727112224777) (lf 138551552344148) (lf 8117450199120411656248) (lf 57727112224777)) (node (lf 892941) (lf 1008911876090396736) (lf 892941) (lf 892941)) (node (lf 8255266859) (lf 882806688410271800) (lf 8255266859) (lf 8255266859))) (node (node (lf 1543675923) (lf 3514795) (lf 7453367392674450538516) (lf 1543675923)) (node (lf 16443187379) (lf 7600923328666862616592) (lf 9002956971651933814852) (lf 16443187379)) (node (lf 64327672045589) (lf 9298276037806919712880) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114419) (lf 1044946177043005514) (lf 16712114419) (lf 16712114419))) (node (node (lf 972878685320429704) (lf 878307490117713936) (lf 972880879511109668) (lf 972878685320429704)) (node (lf 9224227824150620029098) (lf 1008892084881096732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817045) (lf 882810539720867852) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 765686706262540296) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 981880387217866798) (lf 9002857875967457067046) (lf 1826977)) (node (lf 5704818693) (lf 8265006131814288850990) (lf 5704818693) (lf 5704818693)) (node (lf 1925351) (lf 111063492804644) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 9002956938666584981512) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 9002677717688710758412) (lf 1204359)) (node (lf 12953329821) (lf 1135007172595253302) (lf 6936777505910978658346) (lf 12953329821)) (node (lf 15637995717) (lf 9298023804341949300790) (lf 15637995717) (lf 15637995717)) (node (lf 6778560549) (lf 860288695038050342) (lf 6778560549) (lf 6778560549))) (node (node (lf 80396297311661228071944203) (lf 3473729) (lf 9002983962463372509196) (lf 80396297311661228071944203)) (node (lf 8633913991695749628042) (lf 1117024659922944112) (lf 8560280143281303289912) (lf 8633913991695749628042)) (node (lf 647185) (lf 8043744299713359953998) (lf 647185) (lf 647185)) (node (lf 16175194319) (lf 1044938474623066172) (lf 16175194319) (lf 16175194319))) (node (node (lf 1243039678052057092) (lf 3285391) (lf 8117540251321749930004) (lf 1243039678052057092)) (node (lf 93696104730989123407757334) (lf 8265105194513416765456) (lf 9003056051943247773766) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 860280996443275272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9150697582724241866934) (lf 990910671653404760) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537319477261) (lf 878301993364799516) (lf 972892974139195428) (lf 33537319477261)) (node (lf 139100906021021) (lf 100061195714600) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218715) (lf 1098983321835044876) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 747672312182259720) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 6936723446222775697420) (lf 2483200005)) (node (lf 1315106069458231330) (lf 927848738507571264) (lf 8560199070791429079082) (lf 1315106069458231330)) (node (lf 6107553867) (lf 9298276005921082507318) (lf 6107553867) (lf 6107553867)) (node (lf 15638257831) (lf 990896932522786854) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720901) (lf 3244369) (lf 7231871355800711905300) (lf 86321394720901)) (node (lf 16040452263) (lf 864770297587630096) (lf 8117477222917199183932) (lf 16040452263)) (node (lf 102158438020455122562727954) (lf 1080981565829988436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 990899676537126980) (lf 1990771) (lf 1990771))) (node (node (lf 1237127) (lf 3506553) (lf 1044926379994693668) (lf 1237127)) (node (lf 1405158271937331240) (lf 1008892084880736284) (lf 8117540285406610391122) (lf 1405158271937331240)) (node (lf 136904298930391) (lf 1004413776705437704) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456441) (lf 1099005865245966440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88521223348365) (lf 1135014318951071772) (lf 6936741474914936373286) (lf 88521223348365)) (node (lf 1581247) (lf 1135012667535654952) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 945837291984273428) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 7748461248061741924360) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 8117396131735627300876) (lf 4765048839)) (node (lf 1035927981531652258) (lf 1080977173353726030) (lf 1044932977333436466) (lf 1035927981531652258)) (node (lf 614413) (lf 8855446063959214129210) (lf 614413) (lf 614413)) (node (lf 136905372803303) (lf 882810542271004722) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745222791) (lf 3293529) (lf 8117396136133673811988) (lf 11745222791)) (node (lf 11289920815357227327522) (lf 819734302656217104) (lf 891820485607211076) (lf 11289920815357227327522)) (node (lf 51132995624981) (lf 8855446079352376918102) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 1044943972181205062) (lf 16309182643) (lf 16309182643))) (node (node (lf 14563942549) (lf 100066497421366) (lf 882806686598234148) (lf 14563942549)) (node (lf 33539064422427) (lf 864776895999770652) (lf 9003056064037875679324) (lf 33539064422427)) (node (lf 138003542139091) (lf 666609717040283660) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 8559919828922833928200) (lf 8389615707) (lf 8389615707))) (node (node (lf 778273) (lf 131952334995496) (lf 7231952430489609371686) (lf 778273)) (node (lf 9445602264933595545760) (lf 1080983764853276712) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942181) (lf 93464864047140) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 7748515291257270468616) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188972292462395396) (lf 3309875) (lf 7453376395475658784780) (lf 1188972292462395396)) (node (lf 10920940896786378440712) (lf 1080981571400237142) (lf 7748524324844804292664) (lf 10920940896786378440712)) (node (lf 7315628045) (lf 8043744292016778559552) (lf 7315628045) (lf 7315628045)) (node (lf 16846250187) (lf 972882535221231672) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570256915) (lf 3228003) (lf 8560172037099036901396) (lf 5570256915)) (node (lf 12685090965) (lf 8855301925681393827856) (lf 9002983993249698086980) (lf 12685090965)) (node (lf 1761367) (lf 105014769737770) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 111057922941002) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107144219) (lf 963877532305375248) (lf 1098981670956531748) (lf 6107144219)) (node (lf 1548349) (lf 8043744272225569259548) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 891789698409218060) (lf 6241869909) (lf 6241869909)) (node (lf 70926889558077) (lf 882780298319003656) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1826971) (lf 1080971124630487086) (lf 8560172046994641551398) (lf 1826971)) (node (lf 56630687883271) (lf 1008901980485746734) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990891) (lf 122609640030244) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 8560280116893024223240) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 90119) (lf 9482761497348356702400) (lf 1098953083654602760) (lf 90119)) (node (lf 1826959) (lf 864791194952532022) (lf 909818391442309158) (lf 1826959)) (node (lf 14430101703) (lf 9298167915131978907694) (lf 14430101703) (lf 14430101703)) (node (lf 8929278100447367282850) (lf 127556167467044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1122439) (lf 3506487) (lf 7969903243938975268876) (lf 1122439)) (node (lf 10994520702000933650442) (lf 1008926176385433690) (lf 8560199078488010473528) (lf 10994520702000933650442)) (node (lf 43435743043599) (lf 9150593972437638709312) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194667) (lf 1098983324787834936) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161191059) (lf 3178857) (lf 891794097328144404) (lf 14161191059)) (node (lf 134153036562610) (lf 8043708236831480463376) (lf 9003056050843736145988) (lf 134153036562610)) (node (lf 103367511432038939215151174) (lf 111063492976714) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 972892974609006674) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698127515) (lf 1080953530431176720) (lf 990899676335603748) (lf 14698127515)) (node (lf 1423172670715281436) (lf 9298140883638609985564) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 68725718605853) (lf 972882532268441612) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 1044909887320260616) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597579) (lf 3326217) (lf 882782497342259212) (lf 1597579)) (node (lf 15100813457) (lf 102265520816186) (lf 8560118005998136262698) (lf 15100813457)) (node (lf 15638143173) (lf 1008906378532257846) (lf 15638143173) (lf 15638143173)) (node (lf 1892455) (lf 882796792805621798) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3195205) (lf 1098955282677858316) (lf 11476787339)) (node (lf 1433647) (lf 702640709391581200) (lf 1098979471933669432) (lf 1433647)) (node (lf 794641) (lf 8265123242996786741326) (lf 794641) (lf 794641)) (node (lf 16040911023) (lf 909834889686761540) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312403) (lf 3178869) (lf 9003001981259928535060) (lf 10537312403)) (node (lf 135801968418983) (lf 9298140877041540218896) (lf 945866979670638666) (lf 135801968418983)) (node (lf 1777753) (lf 860290892048072712) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 122610042896472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85835946946058649289785356) (lf 927848736091652124) (lf 1044953867785797668) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 102260219002920) (lf 16980123837) (lf 16980123837)) (node (lf 123160135155868) (lf 1004393986301149204) (lf 123160135155868) (lf 123160135155868)) (node (lf 1139548161054572732) (lf 8117333079141820743688) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 9002758782482003574796) (lf 13221568645)) (node (lf 30239724216359) (lf 1008913531800387648) (lf 9002839868166017318962) (lf 30239724216359)) (node (lf 120410416439435) (lf 9298023806540972556346) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 122606687453222) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3277139) (lf 8560036929110215540756) (lf 1171471)) (node (lf 1433745) (lf 1008885487810969616) (lf 8117513251714218213436) (lf 1433745)) (node (lf 1089990970954113218) (lf 1135026961187029076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896947) (lf 107759388057668) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159239) (lf 3391869) (lf 909820588183601188) (lf 12282159239)) (node (lf 16711622839) (lf 7084369465202851627036) (lf 990907373990936658) (lf 16711622839)) (node (lf 16711950553) (lf 990896930509520904) (lf 16711950553) (lf 16711950553)) (node (lf 136905641107641) (lf 5460866824533992112136) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121506572181645) (lf 105564055535656) (lf 8560054953404329705510) (lf 121506572181645)) (node (lf 35738222010401) (lf 1135020364117164072) (lf 35738222010401) (lf 35738222010401)) (node (lf 106390194929471084095537184) (lf 1044940126843371540) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105535) (lf 9002839845076273135624) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 8117414146134136815628) (lf 13355786375)) (node (lf 22542605918217) (lf 119859854393428) (lf 8117414170323392626744) (lf 22542605918217)) (node (lf 6241738765) (lf 927847081992372288) (lf 6241738765) (lf 6241738765)) (node (lf 16712016101) (lf 972882534818578482) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140957193) (lf 3490139) (lf 7453331363877431509012) (lf 1140957193)) (node (lf 16308953267) (lf 7600896307069098344464) (lf 8560199085085080240196) (lf 16308953267)) (node (lf 64327672078421) (lf 9298276023513268551766) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 1099000917913403462) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563942537) (lf 878287698908119056) (lf 1044936275599491108) (lf 14563942537)) (node (lf 94905178124558541550600218) (lf 7896134290838605381660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 860278797688422412) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 7231790284410349322248) (lf 16980599003) (lf 16980599003))) (node (node (lf 778263) (lf 138551552344104) (lf 9002839861568947552294) (lf 778263)) (node (lf 680003) (lf 1135039055815114792) (lf 680003) (lf 680003)) (node (lf 942115) (lf 105015977410596) (lf 942115) (lf 942115)) (node (lf 8658034801) (lf 9002893888271801679880) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 6936642381429482881036) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 963877534855512118) (lf 972868786225610790) (lf 4362346525)) (node (lf 14430036103) (lf 8264979114614571089974) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 7248535588) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187977) (lf 3244349) (lf 9002920912068589207564) (lf 1187977)) (node (lf 12550791339) (lf 1080987066810892384) (lf 8117513249515194957880) (lf 12550791339)) (node (lf 1071978770998051014) (lf 9298276011418640646208) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 1004410481660166204) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 3342697) (lf 909808495837659156) (lf 14161240211)) (node (lf 1499191) (lf 9298086833846011674640) (lf 7969939304621831503942) (lf 1499191)) (node (lf 135804250415315) (lf 630578720997998600) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 1044950569250971730) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 1134996725959720976) (lf 972886377069330468) (lf 14698111115)) (node (lf 12953559227) (lf 9298239962830412316700) (lf 12953559227) (lf 12953559227)) (node (lf 8389402717) (lf 1004423672578670604) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 6789149491433807593480) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3375377) (lf 990868890009763852) (lf 1089541)) (node (lf 319523) (lf 1008913531397734458) (lf 8560136020396645777450) (lf 319523)) (node (lf 127557845958852) (lf 8043744286519220420662) (lf 127557845958852) (lf 127557845958852)) (node (lf 7047274535) (lf 909832139229970470) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3162439) (lf 945837291111481364) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 702640712344371216) (lf 7969876248729490063420) (lf 11142328850567594852390)) (node (lf 1728595) (lf 9150593980134220103758) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 945863680263340100) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537312389) (lf 3342709) (lf 765703198936973348) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 9150666003643397701648) (lf 972888577434910794) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 882780300131205128) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943320) (lf 120959097733212) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127663780156267462668) (lf 981874339434151964) (lf 120953527566372) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 1135009369000722472) (lf 16980091037) (lf 16980091037)) (node (lf 138553499295900) (lf 882786897200971796) (lf 138553499295900) (lf 138553499295900)) (node (lf 1056879) (lf 8117369107938839773192) (lf 1056879) (lf 1056879)))) (node (node (node (lf 882786900221427845) (lf 3195173) (lf 8560090967907697573900) (lf 882786900221427845)) (node (lf 56628540203047) (lf 1135012670153392192) (lf 882803390747803698) (lf 56628540203047)) (node (lf 981897982089117834) (lf 1008908577555513402) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500738601) (lf 882810541734133802) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5301985295) (lf 3490133) (lf 765693307761541140) (lf 5301985295)) (node (lf 1974417) (lf 7600842263873569800208) (lf 9002983988851651575868) (lf 1974417)) (node (lf 8929206034056095482002) (lf 1117024657037197396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1099000917779185732) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416376981) (lf 3539325) (lf 1098971775351734308) (lf 12416376981)) (node (lf 1581241) (lf 7084387479601361141788) (lf 8560280160873489334360) (lf 1581241)) (node (lf 1794139) (lf 105012488142856) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 6789032397843495747592) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8117288054694580748428) (lf 10939433000) (lf 6936777503711955402790) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 136347495596072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564942040) (lf 122605479493652) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056383) (lf 7969840191345168711688) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355901063) (lf 3326251) (lf 7453367388276404027404) (lf 13355901063)) (node (lf 57727112241161) (lf 136350381572180) (lf 7453367412465659838520) (lf 57727112241161)) (node (lf 565261) (lf 9150512907644345892928) (lf 565261) (lf 565261)) (node (lf 7315742795) (lf 1098983324385181746) (lf 7315742795) (lf 7315742795))) (node (node (lf 10805715085) (lf 3408225) (lf 8560136008302017871892) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 8264979093723850162192) (lf 8117513256112264724548) (lf 8929061901273685835922)) (node (lf 64327403610133) (lf 9150666047623862812768) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101522781798484) (lf 1004421477716131914) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 972865490509791368) (lf 837759150552727568) (lf 891816085010481188) (lf 972865490509791368)) (node (lf 138001260109979) (lf 9298086840443081441308) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 860288693293219852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 666607518889443336) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 927848737299611694) (lf 8117414160427787976742) (lf 1319063)) (node (lf 1728707) (lf 837765193840148526) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 107758515421220) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 7969939270536971042824) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 7969660049559096819724) (lf 1335429)) (node (lf 6510092321) (lf 1008913531129298998) (lf 1044926380263669798) (lf 6510092321)) (node (lf 127008023044231) (lf 8043645207327418089526) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 860280998456541222) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3375425) (lf 8117540246923703418892) (lf 5033271307)) (node (lf 15772115115) (lf 1135030262339436640) (lf 8560262128882793775160) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 1080977167783460942) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 972882535489667132) (lf 7449731119) (lf 7449731119))) (node (node (lf 1243008891726479364) (lf 3260781) (lf 8560235087493820203028) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 1080943082922999824) (lf 990900776921169990) (lf 30239992635415)) (node (lf 135804116164807) (lf 122604673597448) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 1098993770618060882) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025429) (lf 783715955829489692) (lf 990902974870536228) (lf 33537051025429)) (node (lf 16980091067) (lf 1080959575597105192) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 105012756578316) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719069) (lf 7969741112153366380552) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 6272640659568023879692) (lf 4630585349)) (node (lf 1400995) (lf 1135009369000796218) (lf 8117450191423830261802) (lf 1400995)) (node (lf 127557845958792) (lf 9150593966940080570422) (lf 127557845958792) (lf 127557845958792)) (node (lf 16040927463) (lf 972882534013272102) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887580933094851559428) (lf 3293511) (lf 81371108507668) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 9297861653864642740240) (lf 9002893916859104002108) (lf 11745452175)) (node (lf 102158438020456222141603906) (lf 9298276019115222040654) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194345) (lf 972885278027612228) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838921751) (lf 3424633) (lf 909818389160312868) (lf 5838921751)) (node (lf 66524816023607) (lf 837755296490520604) (lf 1044946171472969802) (lf 66524816023607)) (node (lf 1549304248956297302) (lf 1004411577682149384) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955258445145505848) (lf 127556167499880) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386186381) (lf 1080971123422527516) (lf 134148204101668) (lf 103914386186381)) (node (lf 516155) (lf 1008911876090232872) (lf 516155) (lf 516155)) (node (lf 778327) (lf 909808494965243924) (lf 778327) (lf 778327)) (node (lf 974959) (lf 6936804508817045258248) (lf 974959) (lf 974959)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 7453313345080875483148) (lf 2617319431)) (node (lf 100617059360903) (lf 1008919577168183374) (lf 9002956961756329164850) (lf 100617059360903)) (node (lf 614469) (lf 8043744288718243676218) (lf 614469) (lf 614469)) (node (lf 13282196222757368004648) (lf 972882534281707562) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13892722831) (lf 3178841) (lf 7305739396888977145876) (lf 13892722831)) (node (lf 32439284424723) (lf 9150368766067990708240) (lf 9003056046445689634876) (lf 32439284424723)) (node (lf 48933972369429) (lf 8855419057754612645974) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 972886377539240006) (lf 16577880243) (lf 16577880243))) (node (node (lf 14564139159) (lf 3506559) (lf 97863783039012) (lf 14564139159)) (node (lf 1531963) (lf 8264979100320919928860) (lf 9003056061838852423768) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1098953083654496264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302006923448) (lf 7453115184498247565320) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8117414157133615890572) (lf 119859854393384) (lf 801732000385220646) (lf 8117414157133615890572)) (node (lf 141300197728441) (lf 1080981565829988392) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564909216) (lf 105014500835364) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1958111) (lf 9002857859474782650376) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9740061023700435124228) (lf 3162419) (lf 8560172032700990390284) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 981902379597906006) (lf 8560172056890246201400) (lf 57728185999369)) (node (lf 7315628101) (lf 1080969471202066496) (lf 7315628101) (lf 7315628101)) (node (lf 7181262891) (lf 1004410481391730744) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 3539297) (lf 7748515297854340235284) (lf 3422724115)) (node (lf 12685041813) (lf 864770298930003984) (lf 8117540277710028996676) (lf 12685041813)) (node (lf 64327135043605) (lf 105012756471820) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 1044946171204460618) (lf 16980549875) (lf 16980549875))) (node (node (lf 972878685320413320) (lf 927831143100301328) (lf 990895278289027108) (lf 972878685320413320)) (node (lf 9224227824150620029082) (lf 1080949679992766492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321755) (lf 882782499154460684) (lf 6510321755) (lf 6510321755)) (node (lf 2072701) (lf 801715503818375176) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 1008901984982138926) (lf 7453367402570055188518) (lf 1269911)) (node (lf 11953940565910645915652) (lf 9150449847353957941294) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 111057050353700) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 8560262102494514708488) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335431) (lf 3408135) (lf 747674506507878412) (lf 1335431)) (node (lf 15100813469) (lf 1135014320695902262) (lf 9002812842170206535722) (lf 15100813469)) (node (lf 13356277897) (lf 7896134305132256542774) (lf 13356277897) (lf 13356277897)) (node (lf 16443580645) (lf 1004403883113906214) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3506497) (lf 8560280119092047478796) (lf 9597722763)) (node (lf 1548459) (lf 1117024662070427760) (lf 990893080339775544) (lf 1548459)) (node (lf 7584096335) (lf 8265105228598277226574) (lf 7584096335) (lf 7584096335)) (node (lf 16175194287) (lf 105015977803836) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046450943836164) (lf 3408241) (lf 8560262109091584475156) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 8855401004873196158992) (lf 1098987168515063878) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 860285394489851912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 1044953873624399960) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 837759151358033948) (lf 990907372917112868) (lf 33537050976269)) (node (lf 1581245) (lf 1008906378532012072) (lf 1581245) (lf 1581245)) (node (lf 123709890977949) (lf 1098955282677751820) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 9002758780282980319240) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 7231871351402665394188) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 105564055699520) (lf 9002920928561263624234) (lf 10773348921001831055364)) (node (lf 7181295691) (lf 864793388674187322) (lf 7181295691) (lf 7181295691)) (node (lf 16040911047) (lf 1004423674323501094) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940485) (lf 3293521) (lf 7453232284685629177876) (lf 9731940485)) (node (lf 16040452239) (lf 927820693310341136) (lf 8560199080687033729084) (lf 16040452239)) (node (lf 102158438020456222074355730) (lf 1117010363385823316) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986913395) (lf 1044942878508122180) (lf 7986913395) (lf 7986913395))) (node (node (lf 1499287) (lf 3539321) (lf 91266713174052) (lf 1499287)) (node (lf 11511308769138242404392) (lf 1080949679992406044) (lf 8560262143176444936274) (lf 11511308769138242404392)) (node (lf 15101272279) (lf 945860934235734024) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283625) (lf 1099005860212703327) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506840682645) (lf 95668450738216) (lf 7231889380094826070054) (lf 121506840682645)) (node (lf 1564859) (lf 113255335444520) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 972882532805312532) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 7969822176946659196936) (lf 2105595) (lf 2105595)))) (node (node (node (lf 79187223900077411688054791) (lf 3375401) (lf 8560117989505461846028) (lf 79187223900077411688054791)) (node (lf 1035923583015338118) (lf 1117005970372755534) (lf 9003056040948131495986) (lf 1035923583015338118)) (node (lf 6241738821) (lf 9150593969139103825978) (lf 6241738821) (lf 6241738821)) (node (lf 16175145191) (lf 882803389875388466) (lf 16175145191) (lf 16175145191))) (node (node (lf 13892706439) (lf 3342681) (lf 828743702544842772) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 7896026197850478526480) (lf 9002902928456405270596) (lf 11289920813158002606098)) (node (lf 64327135158341) (lf 9150593984532266614870) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 108864469827654) (lf 2007157) (lf 2007157))) (node (node (lf 12416360585) (lf 105564055560256) (lf 909828284765110308) (lf 12416360585)) (node (lf 67624059232299) (lf 8265006121918684200988) (lf 1098999263142969436) (lf 67624059232299)) (node (lf 121510733439131) (lf 1004384090159480844) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 630578721870413832) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 136350381572136) (lf 7969822193439333613606) (lf 221207)) (node (lf 1597507) (lf 1080987063388209192) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 105015306240036) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 7969876220142187741192) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1188972292932182022) (lf 3326259) (lf 8117459182130410602508) (lf 1188972292932182022)) (node (lf 10920940896786378424328) (lf 1117010366271782998) (lf 7969885253729721565240) (lf 10920940896786378424328)) (node (lf 1695823) (lf 8265105220901695832128) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 1004421476508172344) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570453523) (lf 3260771) (lf 882786898073387028) (lf 5570453523)) (node (lf 16443220153) (lf 9150449830861283524624) (lf 8560280149878373056580) (lf 16443220153)) (node (lf 48934106587207) (lf 105015306608690) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863588) (lf 122609103372362) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107389979) (lf 981874338628845584) (lf 891820483057057828) (lf 6107389979)) (node (lf 35738222026781) (lf 8265105201110486532124) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 1004411577950584844) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492541) (lf 909801896485879816) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1237135) (lf 1116988376039227438) (lf 882796793678037030) (lf 1237135)) (node (lf 12027736550504854511682) (lf 1080959575597416494) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925315) (lf 118760074313764) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 990866692060708872) (lf 17249018049) (lf 17249018049)))))))
set_option maxRecDepth 524288 in
private def p38130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x444267431b87720c6a9fac811114d49161da9244a7e70fac03580e10831097e11a8071057a097a9f8c31f26fd4fbe052844ea7db061c0c1844ea7d7225c438c95310e14fa60f9820501e14f9e4778841929221029f2c22327c705040ba53e18eca1d8c30353d7846a097a9e7c0a508a14dfe11a937ea79b187c3a2866aa7971d9c2d087a4a78b1a4c12382b2a6d317040709368a787029422952958b420ec43d3527f913e23ce47a88f2a48b085c1e95225827e088c1a48174a1b71d840bf8364922b0efc3b889098d321f6a0ebc5bd077e1dcc3ed41d583aa07b40eb42418c220902463c63300ba101242cc26710474dc440ec07b102b213c408c943104508fe11f92970c42203e939846d253108fe11f8fbf102a203c94292990c12458c13a937110a2204448a866f10b22072433c05900f9216611f8fbf102a4a644079285279a4a6c3c1926508d20a8c82d481d8d621a2a3acc22d109a09023aac7590f821d5240ac03522c5203e40a85f10bda203c1f3928d2532114c2ad84712529203e11f8fbf0c12231c9399163253209d423a905b00964dc442b881d11961ac42f885ed102a114c2a793cd253618242f9884f10a2203c4088909122a195432d85df0bc218b4317927f23be01c401680f308e24a542ad928d097a1b9c345481984ea4dc240ac0a520b6202e23a9298847f4f3494d85f30bde08fc0118091102a17842f185e70d8a4914463927322c64a6486d9285015e0294912905b00764f2c426880b10b2219c146881906ae477c1778269061e4f8c12a50db88b64a62463c3f1279a192c3124815a532458c22d823f0c124a14052905b102a477c40c8867101621349db4819847e4a1405792250ce208b4048801b0be617ac14582a704bd205611f80a520b600ec05792250ce2192c9e68625045a1824317826926e2213440588f90bd20f8c9f0423fa79a4a6c30485f30be217b49eb9163045a20649398047253200b49e790db007a4f949e191df0c5e08fc42688531016205447c88c707ca19bc2f453c3a79a4a6c9eb85f30be2458c40c9273008e00b49f293cf21b600f494c822d0c1217b42f593c3278a097c91282a70ce2090c426885310162054433828b0136231e4639284a7cb1b0c362928d022249129e8c78109ea1bba9e1d163279e436c01e93cd253608b43048241109a202c47c8853102a206493992992786489433893d1250a0f942f4862d27c14f4630485f10bda231e4638452a7874f5c2f985eb27854f3e9eb85f30be24f3494d9163103249cc023802d01e608b430485ed020a491436293cf047a2134405887705c20d5c9e89225053a4f9415a91dea7cb17b49e6929b27ae458c2f985f1103249cc023802d020a4914079822d0d8a18249e7823d109a202c43b82e106ae4f44912829d054e2164317825327c701749f0c41f24fd4f468b1822d279a4a6c9eb85f30be220649398047005a041492286c501e6182494c93cf047a2134405887705be0c3c083928d11f20f9c2f586710bd218bc13091de847b08b411e53cfa2c64f5c2f985eb1cfa39fc13491df04be0aec9e753b7845a00ec1214819a79a4a6c2f885ed27a2213440588c31032010c022905b21b6118c23c84f7250a4a549db845290334f4442a88191156458c02083e127ae4f3494d86090be617c401693e121b613dc1fb53e190aa206445583e1279a4a6c3048107251a137c1fb53d1a7a2458a9efc041278d4f7610c8170a7af01948ef822f0c12458c134929927ae08f29edc931122908fe117860922c609a411f53d780ca477c134860927ad4f663c186eea7af213c407890900ce49fc9eac62d27a71ac432a53cda79a4a629e8c04127954f3e2f985f1008a00b40ac8100a78b17cc2f5826927894f36311846d24e5231e46384f509c64a542ad928c918f231c49593b70dde1e0494a53cb845a182412153c98e36052c19653c7845a090a9e2d1df27870ad412f53c182b2053410453bf8c0617bc1fc53bd89c603e408f53bb8c36090a9dcc71b029614829dbc54f0ab64a341f386c301f212f29dac11f2767214c41bc91d106d4ec639d873f0fb54ebe39b93ad9102254c49953ab8ece15b29d4c5bb0bad4e8e1f693a2a74f18f4191806d04c14e960ad814f04114e8e34080af08a14e862ef86548203040c0808208a73f21dc4a08926a6d31aa424947a9836606f405d820902024da23d3c7a70f7e1ea29b4c235018a00b40d981bd26d14e7609f834502d94e6e2e08492a7334e0c104485d903a217245bc8eb116d4e5e1f483f8915f202c457538987d24e228a3c6710cde451a9cac94110cd4e4e0a08208a72319c43379232a71f2054463538d8c5a100a9c5c80f121121ee40a887a9163203c45853898c460fe243cc94110b121a643c893110d14e1e31786569063248c4185385828a05240164147828e050c0165383827a04ec01653818ece061c2b6537f80e209821e8c3b507a14df605382b705394dee58c8b150a5a2c420e9c1ef03ee074a9bcc183030e114a9bbd377251211ec937537788d2118c93c53758f8e1f140da81bf04114dce27884d925254dc6116823ea6df1f1c3df829506f14db63e387bf030a0dda9b5c06926d301b4104536780960fe29b2c4d309ca44527a3d3651e8e00c401a90089e8f4d947b0803b1e8d4d960198039007a3d229b1c217079d) (ReplayFast.packedGroup 6 0x7ae42581ea903f21240f5481b908e07aa09cc83d02710276414809c80bf207c02f400f9036003a40bc817001d204e409800e901b203400748099012003a121c22d0c26090aa71c04d272d0d961db836486cf0edc1b345598b6a15622aac5b50aa9141e2db85068a1316dc284450b8b6e142a25ec3e70979171e2d985c6a6cb13b49b254b7842e52daa4cc3bf29314eae2de93aa8baf16ec2eb544b877a512aa33c5bb28cd516e11a945aa6cf0fa49b3542b8b7e50aaa37c23728dd51361df944ca8bf0fbca2f43a3869e0e8a9f8c64727e149163f89244a84f19dca1353ed87da4fb29f7c3ed27dd4fde36e93f6a7870fb49e154e18c2e4eda86dc3b721b54f3e1f693ce918f0f8c46353bf80964efa9c0c5a127010b0e1e182c2892f170424b54df87da4d9a2b4c5bd0ad111561f68454889f0fb4227444d87da1132248c5c10921123e2e0848e892b170424a432b87820caa197c3c1065d0cc61e08330898f0fbc263437b877e0dea1bac3bf06e90dce1df837284c308d4130425d846a0972131c23504c54df611b937c899f0fbc26744c987de132212dc23504b514962df85248a4716fc29145218b7e1482194c3c106510cb61e0832c85df08e4177429d846e0a7220cc3eb083111461f6845088a70fb422944cd87de133228ec5bf0a39147e2df851e87bb0ef41ee45d38b76174a2b8c5bd0ae115b62de856c8ad716f42b5456f8b7a15ba9bcc3ed26f117462dd85d08b9f16ec2e745d58b761752a5fc3eb297d52e61a694b8a95b150ca56545987de51629dcc5bf27714f261e093c8a74f08d49d354dd809a4e22a6dc06927ad53668ae84f722d5535e9bf82610c7a10d212fc64704bd5356a5990cb242213b490054d3807e0fdaa68c11f283b50741fb54cf81f2520a430c93910c151ee0a0947b02dd235647a88d4910724e444154cd851e0dcaa65c18503995326376892d87ee22ac49654b181ee520aa3cd4b128f1531e41c892ca98b01a406e93d6a98708942a48174a98313548b954bf80e2191c20c54bd844202e4075939881bb037406c802c87ef0f841fb54bb8bf200849eb54b987821c4409f832ca96f16cc3f885c6a6df06349b754b5a96a135427784eb21ed52be1bf94aea96b52d427184df21f152d688984f725d9132e1f784caa96752cc8fd84f7218552ce27784eb217952c6a5890c109ee47e2a58c4e309be42f2a57c58d28e152b60a0947ca957083c1bf817b035552a627192eea94f13dc27192f0a94b063ca51c0d10411527e3f485b7293a12c447088e312a6252447688d1293e5052a50c17b0b6e527425888e111c6254c4a4883f11a206aca4fc1db0a1121164518844a8e3085ca38549d82fe1d842588554a93708840b654998ed20dd2859d0b3230642b426e9186a92f14bc2958bd48e5f085439754958d361a643035493878204fc1945491830200b2397c5b30fd25054397948f91e224de49c8936976b26544e589db291e27125d9cbb1176612c45da548f86fe51c2a46c63d0cd5522e303866b27c22422a44c46108f6423aa43d10125fa135c97a5485a24e4c0c27093488f3f1f043e4879ea9070f8401f811d283a0fda265c6dd099552060c180bb039951fe3fa87a0a8fb16fc38b840d0a4551ee2df937f28b61c5c2915479a196482c27092009bab375478d84e11d9d51de87992cb09c24adaa3ac2250a9205c2265c111099551ce3fa890928ae181aa38c5b30fe2171c93f83d0a8df0fb43408606a8db16ec2a482250fee174a1bbc3bf06ed51ae0f681f702d951a626684c7028a150c29154678a9208942e9486f912a21baa32c1f5040605b2a31d45328c308640fb81d0a8bf041c266545da8ae516a14dc2ef005a0a6c0c68378a8b7019413054598b7a16fc26354578c8a19043ed5455851e0dd216fc23305bd514e10c816c98a72de4629837f18f151461f781070995513e27092c6a89b1da41bb50b3a89a42bc26c90b2a89b13cc270919e92131fd4484544b8ff20f72a24c3ef09952436486882591d62092a23c22102e9511609f832ea5bf4b7c24092eaa88708d431e825c87470ef411183a307b9217606482b28c6318c436383190bd2095442e890286f30efc1bc5441877e1da41bc543f8c1e195aa1ec6710cee4ba2353c6a70d46181aa1dc4ff0a6950d611880950519175e40085d6a86750cca1a9439a0ea11848505435a86650d422f9078a86f183c1fb543588ca50ce846908908ee41baa18c473285f11bc22e92e4a85b1f243df8756a8570504290446788ce118c980542983da07dc0b754278462026c14648ab91d622aaa12c1ed03ee05d2a11c0f9007a138c9dd9421a766047241cc8eb1071507e35c86b70fb55076456883b912a20eaa0dcff12002137c7f0541988ee11e47af54178bea17dc3ba537f8c8e4dfaa0ac52f0b8d124e2dd80d70925504e1de880504520f72a08c8050ba9247e4a38949123d503e3f283ce8f53030405d87a900d200b2a06c613006a4f1aa05c6170ce208c404a93b7051650269ca884ca80f1b1427780f7023a0b7c43b8834a80b0fac2e085bf08314ffe40293fe8e7b1cf43a587daa80713bc08e540181360a2a43bc94110ed4ffe2dd82290bad4ff611093fb81ae03c29fcd3f904e209ac89a53f9a3ba099c8ae417782ee186c30b930882ef462c309918c82e705cc0f78176a7ef)) (q (ReplayFast.packedGroup 6 0x4f1aafac6c50dd957ce37695f1925e57be42b93c6abdb215442788252716020432d955581ca5552af5c6d128bd57a61e083c32bcf019412d55e5876e1d7c47c55e3896210f42be9322aa871b6caa155e18ebe1e3aaefc03d047553a640094e8abbb1f0429155dbab3e1152a86d39b092a1114a8655d9828205baaebc03504e2186caeac07d2ba720549b855d183221dcc2b655918fc65642ae7c7fd0ea5573606880d3005902263fe85d281070224041802ca9db53b41e9544182f61d7c1b2492187365102114c2291241174e10f85d2ab97089c9d455c98e1204dc18e55c78b2606b2ae2c59317a1570e30e83f6aa330e0ca8c55c1828e00b4172832cab7f0ba41bb55bd8e0a0c72addd5bb25461ca49b055bb8e4a1cb495341a58346069480b55b982961492adbc7030e6556d60c081cca85f50bca19410b821e042c10455b3a65e426c23192faab63547409f82f702e156be2c785910b122deaad6c34f02d956ae0c28395039956a6ad48b2b09322c32ad4c4a7093a32baad3c3bf030a0822ab1c0df0d3a558aad2c18506f1568e64c84a116315686ad08cef165e128465955a1ab4212ac2518caeab432cac24f8b0cab3f1aa40708494ab1704dcac5559d911a2262aa5c39d2a9553ae10b94eaab33566459584a5165d566e0c2944cab33129c2548ceeab2f015c12a55958296148aac9c1410a4556462e394a10f19563e1f783ed0ad556360c281d0ab171c2418d558983160822ac3c7bf0f8615bcac2c1f92735316e3af875d18b5560ea8b81acaa3305ec3af9519035956060a09422aaff4e2c424486d902e21b2a48c5c1092a08242059490aa6b087ca9a557d8ee20a5c1bc557ba59e43ac27b92aeaaf33f448f7826722ed55de4009466aaeb102c24855739faa55c68f9826722f555bea21956da6fe10daab5c13f02e155a60c88376aacf1fdca4f556591a623c2ab1c40b09295586203842eaabf14ec263555d91c623baaadc5ed278555661e881ad2aaf210c44f55558d5a0b4aaa9c805293d54b6a9683f6a9cf1fdca73555182821492a9bc17b2a6d553e0c08183005954de1c19536aa9b1b44a28554b830a5102aa4c7c10f921e92aa3c29d0549551638987daaa871b5c3ed55418cae54fe9c5884eaa7b4de424b553b909a4f1aa9cc17b06fe06b2a81c3852a05547e1c1951eaa6f1d7c1b35535900217529c9c5bf272554ce4808898aa2704a4a8955318a7e4f8aa97d3712a5b215c456552b83fe05b2a94c761087a155aa93c2930d0554960a3832eaa471dcc2b85521817e02e4016551f82f6164c10888ef108202d40d6551d827e0cb2a8dc049018954663c79517908a253aa8ac17f0aad544e091802caa2307c40ff816eaa1f18f4a85550d8812181aa85c06527ad542634f86baaa0f18f49eb5505a9da0f42a81c7e507a15406400949ea9ff07e407854fd844a1742a7dc75d0aad53e604793fca9ef01d41fd8430a9eb101c24a94f38fa2148aa78c20f29df1fbc1e854ed9066227aa73c5a329cd53ae3f883d0924b228449254e9844e1752a73c21f0ba953960a88208a9af05f43ae84b10aa9533634b82b2a98b18f4a2d54bda71e22a2a52c1ff02e9528648088eea93f1524a4ec2252751521e10f93a8a8f701840318208a8e7205c4145469822a05b2a2ec1eb11f5515634e8494a88b1864a6454378d3a1aeaa11c4070a4550563f185930b8d504605f94bca81f08d4a39429b84720a6a3d4c0490f51501e30c8758a8071604a50540187de51a29e8c23529ad4eee11a947aa71b1c0ca4f472f8a5e1cba9b1c3c1288918c6117863092b308d4a2e49578466501a42cc03510b1255611a94c492a752d4a4349518066500a4a4c7e92829251e30993d09287186c9ec4941877e533249cc5bd294924c62da949c88cf11a4233492b806e50da484c76512110fe61f683f890bb0eec42e492387865152490c5bb282124761da940e920b08b4a1148f58cee5002475c3e32719239e01e93ba880b186c9e34241845a090216dc23305b508ee116823a87a70ed41e942b187760ac2144c23105110a36118828c851708c414543ff87c60ffa1dcc3e308090c761dc831c84ab08bc12a4253845e094a159c3bb05650ab61dd82ac855f0eec157428784620a1a170c23305c10b7611982dc91470ed49b143cf876a0f3a1e6c3b507990f2e1da83ca89770f9c25d440187c61002201c3e3080512de1f384b6897f0f9c25f44b987ce12e22abc5b50aad154e2da85529143228c4504875914621d20f5c8f503d5233e47a88ce908723d4421489591ea239a419c8f51065003e44a800e912722544494857912a215a413c895104d21fe44a887e902f23ac40b48dd91d6237245fc8eb117d20b6475882c919323ac464409d92460272481c923124121ce491887290c7248c43148cd92722332469c93911a524064a4894691c72524471488d9292223247cc95311f1206e4a9881a91c3254c470488b92a6222a440c953110104e648e813891ff247449548db923a236a448c91d1121222648e8888917b24c445e488f9262223a415c931105523664a188d89177250c45d48479282211a404c9411011230e4a088c28f7b25643de48fd92aa1ef247dc9570f7923e64a887bc8c6b241431a45e991fe17a2425c8fd0bd1212647d85e8908f23e42f4483d920617a2414c9010bd1) (q (ReplayFast.packedGroup 6 0x208403e4e37877e0f0c719c681015e0a726b3c2af07820f0c6b385eb04b938be01a82408caf55fc32b4e2baa7e1952712c671108d388600893969acf359c157495181ee0d04a638950868318341a04e1d8772178425d4e19a71e22d270bc6112a8209021a0c6c50681375e45788ea9b4b232442a4d6787820f0c9cb801104b5346640b885499f70f041e1864700e2098a62ac3c10786510a5a7c3c10786113422785f50036098a157c2af1c7a11c47224b45803603124d1d5ef11590abeb1c82af1b4a1f6410287c70faa5374a71872b1c9217b47228e410d761ac423a845b1ace38bc9e793c3092a156c20d8e331c6e1d3c26a8725199d1ef6a81877faaae06aa395c62129c51c8ea9693c686b718b41ff42af8e460abc724835b1c8a17b427a8e3d09c638cc23a845b1ace38bc314c55b27850d6e39182af1c9213dc712862910aa5874720882509de38dc6eb803d26ce10a46b38d1904ea106c715805901ce01ea157c7232c5e375c01e8115040207cc1578e3d09e613a47128e3708520d6c42a8839022e068c71082ff02d90abe391962f1bae00f41578629109a215443b8839022e1dfc3de872b05fe0bd43a38e211c320dfc17086bd2c6e1bfa3dec6232c711cae70e877f0c52213c9c58723022a375c3958e2509c238cc3689627060a1e74b1a86ff1c821c7c13996011bae387472082730c3a00f4af68d188e571dfc3148855104a375c01e8c4708521cac6b3477fac5e375c01e862910aa20e408b88250e461f1c3ea8e3709da135c7128e33188e188c3688d67033e388417f879d1c3a1bfc3ab842b0e573464138960a8e4758bc6eb803d284218a2315c37f070a3152314cdd7007a4f1c30e86111c4a3904215835b9bae00f408a820103e60d6c30896291c810d6e9e38dd6855f585c157963086831c9427786ec855f57e470c83bd0e4604540f981fb06fa1cac0e683bf1ace067c5a7835906b60f045a382d91bae0d047208611007a4f1c4298891071a268c1e18b45109a08b467d83b31c8a58443bf88470c5218ac157472babf2386439583591c2d1cae391811506fa57e4182872b1c92375c1a08e41077e0ef46238c3f1c4a13b471b816b0f7a2e92afcd6271c6657e4b094e178542385ab09cdd7068239043958e4905ea3874139837d0e4604540f981fb077a359c0e6819f167157e63958e491bae0d0472086110e4600f49e388552c5a13847128c478c464d9a395c37d1bae0d0472086110e4600f49e3885311fe045436f95f90616589c71984e312863912391cda506823904391872b1bae0ef41a9815f17761ef613a8d188e570c04724872502c638da391cdd70682390430883bf07860ef470e8273047a21449ed8c4706060bec7108e192c261cac3918ba517260d6c1ac812b16720e0c6eb83411c82184467d83b30f7a3914b08868aac27584c6eb83411c82387413983bf077a2e92b09cc4705f638641818e2106b258ec37d8e170542359cb098e44ac77375c1a08e411c3a09cc1de8bba988f375c1a08e411c3a09cc3e387d5077a39243a8872717750d061a08dd70c3a38946238115040207ccb19c42b2c53109c0b743419bae311c01e93c710aa214c44896291c92187cb19962d068258dc1c683ad1c4158deb1b8e21033e359c9b396399c8a11b471256378f3a165c71e562d907258b2b19c7772c660d06b148e490c3e375c623803d278e214c4448855107258bcb1a8e25022e4d9c1a056358c3e13b42708e371c661d0cb0cc6d10dfd0d066b3861f188e375c0cf8e2105fe3874b0c8e3709ae13b47198e250da21bfc38f834104e210ac68c5619988e187c3a186ff0da238cc2709618ac67375c623803d278e215441c962f023958c61518e20abf31b14afc8e18ac5b58b4b17c0f901ee38ccb138e18ac53375c623803d278e215441c96291c3203dcb16961d89de13dcb0e562d9bae58ae01e811cac53375c6239627120a38cab13c3bf0782589608886dd05dd588e151830cac3718849b355f9877e0f0435e86c305de04447194c479b4a311cafc82a31acd57e6b0d8da4988f375c1df83c11c42311c70c82fb020a3924177861b0d7a589cafc93c710a623fcb1196250dd957e66eb8035008257e468c5627877e0f0408282ef0dba38cc17d8e4909be1354b0e5625877e0ef43738c3f070604ac5ae5623877e0f0408282ef0dba38cc35e8dd705f6392430d82f31c3a1ba4377872909be587671b9619884e3892623ce45188e58646b356118ce2584470b4c479c4258741df83c107860ef415080ed1c2e0b4c1ac8c0b174a311c1808e1d067219a46224c479c8a38843e783bf0f8e0ef472487a10f06311ab10d3db0d15587e0018005051a21a4170561d9bae346401a8e212c2e0a8470b8e4506b2185c33893c7109a214c9ca88771122509c1468387071238bc00581950eee1e1c1708e3d0d9638cc2ad85acac2f585c6b3561b9c8a586623d8e250c42584ab0bc4751c891ef634982af855e21d43de5615823a531c376561388f6538c7125611877e0f0c336866f053a02bc717560f8ce250d2415c82b10a158369cd8418ac17039c04056098c5a01641dc5607807a581608e93b326e150fe316943eac071b2c07f84baac03108ca1f862d1c5557fe47f8852abdb0f0c1de95ecabfb20e408e55fb8a4e05baafcc42b1c4957de08e883710a6) (ReplayFast.packedGroup 6 0x11b474f40999bea01dc04e8d751ada356c020861d278e213442a885310a220e49ed8d9710ee4e5467b809908c235aa065c0f7022d02766fa8077013a36b401e8e5d1a0a3b1430b93c7109a21544298851272a21dc41c93db280e026644880f7055e0d64338809905b60a241238440813303dc15783b306b219c4144828d05c20e241c582db0d160aac15480990d8e1b243f7819b062e517204ec305061639ac020861d278e21449ed88531122213443b939510ae02740658197054236a20cbc359032e0a2414385e300160b820cbc35907c2372c3388197051a002c16d4197855e093c18c831705520aac1ac8cf9045e0ecc338828d107a026436481970d160e241c587ef041e51720cbc2af048e0d640cb83870fca0abc1278319062e0aa41558359284e36d467c822f077e0ecc33887870ef20a3441e8dc311f60264365889503d636ec2ac82130ab62d540608aec832f0efc1de95408197010430e93c710a622444268877272a0abc07b84e109e613b4065835905b6509c17085e30d7a0a2414682a9013211b40cb4441877e0ef4aa08116832f11040cb87471e45065e0cb86fe888317b47978efb0c523c420cbc3330eee0e2c0cd8d0b27b1032e150846d1cb1027630e80412c22584c9e380f707c20abc11783b307820f0c1de884d10aa20e408f819b032e2fbc1bf8c1517e20c5c16c824f049a211c404866d0882032c78b809d19fa207a5f7c2af077e0f041e18beeac270abc1df83c10786584ab08c2af077e0f041e196111b52584e1ac8bef981a2fbc1238ba6ac2338dc6da84611b9539ae2368e6aac17215441c8116ac03228449f487f85c221fc41e55f98fd61ccc49f95ed91420f4a9ecc2af07660c5c12381eb113e0efc1de8ba5175a3cde3f583d29d070a8c1834e0d8bda17f437f4c3f870630fa03bc0771beb37b42368e0c80ef01dc30e843f8c2e3b1203bc077087e4f64b138df509c23cda6facdf51d0655560208dde9d27005401180c49d070abc132846d1d0537d60208e931bea57da749c3bf07823a4c35e82ef01e6520a749c0412c4e0bc44828e931e22250caff8242aa830e145d2543f808253229ecc46d1b953b7e02b88589beb03cc6fa4077887e589c1578d751d5a36b401e8edf00ee50fc9b8826727b150fe27180f9284101de072803d055e3b2c17a8e7304ca4dc442a882500ee4f660768d2c80ef015c03b4edf9d8a3b7c1518e8a9dbf00f4b138ead077e0f049e3885510a620e447f8ebb1d961b4c177801500463b7c9ec54078542393a9ecc0f9022d3aee27186c327b110feb1382af05f6347c35e82f305ee10fc6ba8ead1ce6099411e885311fe3a2c76587cf0f8e3b143d0894309b6135475d8eb5038e35562a485ae9a7f0e04374443f85e60becb1382d51a7e355421f80412a5a101221fc041055e10fc1328dde9e2f0efc1e1960a9aab355478b84d302c23ca26aac4eb09be05847824d3f85e60becb1382af280e34fc02b80411aaa5752a03c0411bbe3556157826504ce348a69fcd3f09be355279ec7270dd93cde2368f109e1b13841fb4edf832a0312743c3c3077a0b4a734c84d10aa213c4578825271618b402c95ec9b030d64b0f4d6b9ad638dc6c04e638c5a195272dc3c3077a4fa435d82d29c7b0f0c1de93e905a531563689448887f3a1c17d8e5a855f0abc62a843e9c0f17f414e4df581f20efc1e0962705de1b4c78b4ddb812a025c7278e371d4d359e45b8828887f359c21f8ddb0c22183c6f64ddb9d7e1874703443f9ace10fc1574d91861a347c1834d4790ae08f268fc3bf0782347608282ee98570cd46154cfb8ab6131a5a7c4f7296123ae02088eb26e11a1e02c86868e4700f413895d48d0f09d4aea443f99f60f0c1de843f1d423afc6f6862d2bd234b402c8275006a4dc442a884f104a4e2c03d95550ca910fe3918cfb1a3e10fc2368ede887f36443438e0d087e351a475c84f271650fa21fc0410c5a1b1411983e100b209d471e9541115e211c1fb840309e2137c23f843f1e5e3c4477d855b169d1a1e6c8862d0d8a08cc1f083bf07820f0c34395e91a26016412d825d003617d414e8ddb0ce211844148df5116e57e422846878d8a0efc1e083c30d0e09d412d825d2bd223ac00d85f50ce20a7468e4d1f9a3e34cc7344d1f9a66347a6efd52d26e134ce1df83c10786398c12d4687808208b431683e126e2501c42a884f11564e2c1fb943f0caa1b8c34388468e470efc1e083c31a661c8c68f8ddf1cc7007417785f704b9377e1e083c304b5347e67d83c1078639747318ddf04b601040328d1f04ea371e72093708e473afc7038f3d1cd20104b1382fb1e1a371c27087229a6734cc75f8d919e6e580423d8d90ac0358042308ef4ac17028c14e560199f61f6410283c1078609742fa8495279d57e623f84029a6757e469995e91a5934ce6998d47abd2353a699c4611a8e38dc69986712c0134ce2308d4711d61b2c6994d47abd234e2699c3c10786096c12e95e9003617d469f84530ab611dc6a348eb88c20f84b058233109222c467d83c10786096c12e95e900a2006c2fa8d331a72114423f88eaac1733ec1e083c30c4e18b413180651a655806af48d1cabf301d467d84329c8300dc72055ed91d601ec2518654aa8300d4a974e4990ae4dc2722c03526e2390602c8855104a01f271ec03500b2)))) (q (q (ReplayFast.packedGroup 6 0x189c325841f1c5a516c0328c2d061e3994b1b80ff05be21f441c962b02be36e2a32d62d1cf2369c2ec864b0a4e533c6dc815f087139e6316862f28ca58a49ef8e791c6a134cb1654658c5a18bc32584d509de519471a4e798c5a18bc32593df1c6a135cb218c471ad1369e316862f0c96369c71d8e792c8635a4b1e8e352cb2134c26a962d188e58a2b2cc62f0c5a21fc325963704e6369c71d872d0fa61f143ab8bceaca7071c2d3563d8c9639e4a32d3b51b713b5673294bf1c3539e610181f51b4e04540b84da79b4e519473c4d7f883618bc3168d1b00661764b1b8c4726e235fc42a80e7104a020271ac5bf0b8238d4a5f8ed49cf339e4b29864b05f636e273cc62f0c5a21fc6d38d1b04ee58a43939637006a39e4b1e5465822a5192b2bc27326e1369eb2990db0c5a108c76a81611b4e5964b2b80f90bb2047441b88a908520fdcb16565989c210a4b165657807a58dab29d65304061f4c196862d0c5e189ca3284232cab516c716565384061f4c196862f0c5a21fc2ec86272c6e09cc0b08d1b006a4dc442a88251a6e38b403e805104c134dea02805100f9346e2df85c11a6e52fc68d4e798bb24dc4427938b0d62196a43fc5bf0b8239e4a5f8e1e8eb308b443f8847000a1d62b28c2751c5d35a62df85c11ad1593e01a80572ba9208643c8820ac6f16fc2e096369b9f209c45c4db99b72373ab26c16b085d36e6b218d5f0b7a170422d8db8ac9716f42e080a508a959262de85c127dd36e69f78db8ac8f241c3294cbf89aa32fa712c2310c163892b22c0ff0d9621fab21c4751c224f669ec850508ea373cb1e9643276a3c52b1ec5bf0b8218bc316963cac8716f42e0822d0c225914b21866d0899591601d8611109a4dc4b1f82731aa6057c742564387ce211c36586c31cda0bec7a256419c564dc2b18c4291a2d5686240961c85bb21dc16e53d9a7b2568423495a11bf2538428293b51dd202c43eb87c52c6234f423d8eab083e10a47698eef0d7613fcaac5631909e4e2cb18860b04ea4f4a129c62f00ae09bc12955a1ab4200ec708563f8c222062ad0d5a11aa6141470882750c224dc442a88252c7e01f2ad0c50502be3a143e287d302c21d5c793872d0fae1f142dd85c10d76023cad0563f8b7e170402c80572c7b3b8ca5f8e46ac7704ac2d45639862238a2b1bc62f0c5a37666ec94bf1be558d610b87f107a649fca5b53d988ba36e26d9c5bb0b7a4f643ce85a4896b202425a88469b4f16fc2e0862f0c5a369ca5f8db2960f12040738b068b8b139c2e28ccaac6316fc2e0862f0c5a38c4a5f8ed2ac5f05846a1562d8b7e1704317862d1db338a4a5f8ea49c7716fc2e08e3b297e3b62b14c5bf0b823934a5f8ee6ac3f0d64a1353d9988e16ec0fa81fd0b7a53749ec561d80ba18cc20154c78d86531c9de4b078b7e16f42e08b0509622c1ab0bc06728093cee3e687c50b7616f42d285a703961e8277cc015272d14162828ef908b63ceab08c16f060205d2ae9c5bf0b7a1704227844d004636562fe84ce8a0b16f42e0850527de3652761c5bd0b8202bc34084548a0b3cec23d95b91d85140e0738aae890f1e742d444858a0a140c243848528b956e62de85c1089e113400985ed272d436e2df85bd21b5531ea6386eeaab316fc2e095b92ba63284aac9610ac271f5c3e286baac23128458f5559840e07d4aac55d3840e16fc0fa85c1093e12acaac8b04ab73081c2dd85bf03ea170464f8cdd09462c74aacc08f01e155062dd85bf0b7a170466a8cd7093e3272a7fc7ef0799523ea99878ca843574c0405407915a209c43353b58b7e16f49da4da189ee13846d08d8527bf1b44a2c53d9839a169a9dac1070991436e1f793f69ad335fca5f8d688ba71fdc2d185d29e5f2dec2bc8b729e2f1dcc0c883789e2316cc2c586e71292523c3994efb872e5132735c7fb0ead2236085944887fb07b4a7f425180ba094a09ac63d1859017e423809504624e54a1a828b07ce230c40484bd097604d4066825107fa436c446805e9193232443e4e598ff61d3c6e5c7d10d75370e39285309b77067c9de4db58ece15a26d4c19f276a4f1a473c22d11cd369634084529b3b182c9ea8d7baa7e4dc207ec2b527ad024e1f380fd012620226b7c16902ae08226b6c5a5030e16ba6b5c5a50b5e356e0c3857099f31ddc0ca85ac99ef18b402c8402985b0c7c1304c0d8ed21e825f7c22d17dd2fc6a1094e097df36944734beb8282147a5aac7c90f822d2637e87a095db1c6cadc488fa78e0e2c4478850903f00ec01a8f52862f03fc1708317278d1d1e40f85dd047a21349ca88770e8d207e16e961f10f6214c11d4779807a0d6407b828d10d64e5443d884d05c217749e3474785ba0b6c2f1800b05191b2630e93de83371fac04ec3cf2c021cca04cc099013a066a2acc61b0d8a4dc4220c2df062f21dc426419b854635d204ec0991bea0a8c6ad80771ada02746b584611b2d027607b8cf70c3a01041f0819b062e35bc17f809d1b390c5e157822f077e0ecc1e083c3077a0c441328c0d17d630549b8836105520a0c1d583ad10aa205c5a48c2d00b6083ca81881b112d066e07b861d008213b427b8d871b3a066c17f8d6e83370abc188826526e2213443c887705be178412a805700ba34342118d7a832f083caac409d80820abc11788e701ee508204cc0991d16) (q (ReplayFast.packedGroup 6 0x325c66484a1162d12ce267860f0c9612cc68d8db9007e348268dcd1b0c1e34861fb88a727164f52259c4cf0c96110c6dc84b31a3700dc02081611a2d12ce26c860f07c634dc68d8d4b115e12cc423822d04660bec6f044b39a6e12cc36583b900b20bec0b08d209a9716ec2de884d26e2594c7024d1b8c1e19b4337964b1bf24dc472081611a79120e24188fa8d0f311c79d45e9885205ac73b4551851e2482221c4431a3600f43088551099e17a46a586871a61352e9ef803d0c2213843438d428bd3110c9ef8d1b007a184469b85bb0b8217a427684e11e1205ac73d827326e2213c9c5865510f7129424d8bc28bd3110c9ef8d1b007a18442a88eb109ae3ae40b58e7704e64dc4427938b1a6e19543588ec88887346c01e8611045a154426783e31a6e16fc2de85c11a9638a476784e31d620fbc9fb84c928b239840798023003a17dc35e85fd08aa3aac2218d3128b60c3c9eb82df10f617a415a86771ca1352e68d8611045a154408a84cf07c634dc2df85bd0b8213dc6ea8e4d07de4fdc26494591ce203cc011801d0bee1af42fe84551e06352c16f830f04c1110e308822d07c6016440c884d115e2024423844319ed352e43d85e90cde3d1268dc5511a3637c427b8e149a37346c9ef8dfc9a3715442708df08aa315442f794590c4656e46a584e31a3515462a884292b72356427784d71a964f7c68d4d599dde116c7934d4b9dd2116c78a4d1b9e06116c7a24551899e16fc2de8d1b26ce154477c84c88aa315446a184e31b6635622a8c1151e8e56e410381f51a9635946fc85511bf9352e30886869a3735fc68d84dd1bfa350c3088275006a016403e8827121e4f5478a4d1b9c0a352c30882751a36209c48793d51e6535fe2df85bd0b824f7c2649459004617f422a8da709ea38546ac8d7f1e05369e7028d4b1de635fe13a84811c5e33dc6b4c8b710a9346e6a58b078066219a495c0e709021ac4585455181e22c1a267c4cf0aa115661bf811e8aa316fc2e08dd8899f192c2678db90aa24ed471a45518c96133cb218d691b4e346c01a8611045a34dc1f385512c521b0c2ac892b108e213440c492b8cda592c7328ed28ab316fc2e094bf0aa258a436183e70c96133cb218d690c2208b469b8e470ab2211c4838d7e8ab319b4337964b1c6115461f384cf0c96590c6b48551188e15622a8c4cf0aa2369c68d82750c2234dc2df85c11256229c9c58d7f297e4f4c7714d7f9b4e346c13a86111a6e4f4c72345598b7e170476c45518c96590c6b48db90b7616fc2de85c1276a38d46bf94bf0aa23a9426c96531db5154632596431ad236e49da8e350b8216fc3088d7f297e38b41f38da71a3609d41168d3707e259242ac8ee31da6584c2a8866f2a824f4c259957e9c5b58a426d8f3b1db535fe3258db9276a38d47168e3f2c52135426f8d7f1c7538fe3258db9276a38d4b218d690b7616f46238e2909b2594c71f44cf9b4e346c01a82750b7e17047868e3b27b2133c71a84e309c21374b148559297e35fe20d8e288ab33a946d98eda899f133c2df85bd07de4fdc9ef84c928b235fcb14801d0bee156427b9405061e3a9471693bf04c635a415382b51dc6502c72953d9899e369c68d803504ea1844b0244cf81f203dc2678e350dba35fa9d9d3b32c553c366d3811503ea080cafd4da79e1a369c6b44f0d9e1a11d47714da79e1a369c2fa964b1da6116c77150dbac164f1a267c5bf0b7a03cc07c84cf1c693c362e085bf297e107c714846d1c8d39963378ee29b4f585c6f98e651afe369c43f82730c2208b486d8e3507ce585c69b864b1e1a394ca978ea527b235a4b248ed30cee53246dc82fb2c521b0c423884d04794f66b0b952f1d4a39946bf8da710fe09cc30890db1c6a192c9ec803b28c954beb0b952f1ad211ec771552fac2e16f42e093ef2a5d3c367328d7f2c2e38b403282350c963c34b218db91ad2011408280a3005a0fa47528ec32a5f115c7694f0dac2e39946bf8da710fe09cc30890db1c6a00f49b88855115653247868ea4a99339946bf90db1c6a369c43f803d04e61844a32d37110aa20e476a84291c753b5607c84d7023939e627186ec9ccb585c716806504061f4c16a8e65065a0982732d6171c5a386e1a2945a9b4f585cb1e4d7f8b7e170476a4d378c5a18bc3258da71a6e38ec0b58d1b287e18b43178d7f2c52189c69b8e3b1c3658b420d8e2d1b4e17642f085bf0b7a00ccb1b8819109a215443b88392a5e399471a96550991399607c84e3023935fe3168e1b2c5a18bc69b8e3b0852346c6bf82752c6d386e316862f2992386c27b84e128ca58a270dd4c90c5a18bc2ec85bf0b823994a5f94b11c36436ca678e349ccb53242ec8da70c5a18bc73c962929620bd47325655803a0982a97c30f063e399407b82de9cf3532401f96370bb2178473c54c98c5a18bc69b8e3b1b4e192ca1fc1631b7139e6a6483f70c9a54ba69bc62d0c5e39e469b96292caa58b4a1f9636acab18b43178d372c521c9429387d30c961f143a78e791b4e59546dc963702be2f3c13a8d1aacab18b431785271b4e189c08a820303ea05bc1a2841f2ca958f67168065185950fe39285d90bc250fa69bc62d0c5e34dca32d3df1c6934dea328e792c7a58dc317862d1a36149c2ec86270c9600d413a937110aa209469b8436ac7b369c316862f0bc2) (ReplayFast.packedGroup 6 0x4f647315421806a50829bbd37720c2414c2309056ab631e1c3c192a0ab5b400c7f584691eb9565601a9589aca2016440e557f82960cbaaa0c03500763d7aa9cd62110a109463198250a75f4ebcae45531a66e428c2319304aa5f083c0ecc385123906c69aa909908f64be20d7c1af03b206c25a4c7cb0f862d22a94cbb9066e2e82a81cac9157e535e24f8ac6a9a301b413054cfa31640cc231919a80c7018c2925381a702462c2379032a993321424c8c6ca98f06441bd546580e24f5aa02c06d28092c2e58584991651516663684a1190951061e796010e6d37863828de0a80f4dfc218540586460982a00c53f2b254fde45783b8a4ff00cc7be48a3a96e49fc45153d9921a01ea9eac72726b14f4e0c28376a78b0d6492e538da71a46042349026a71b11ec230902aa70311b479ec475204d3cee984933b08c6429a797c6c501ee0b8278ac725241d30b62f785eb063e30b400e82ee9e23060408947a9846a1ea2786c3e72c890c5e365831697e300ec5f8488da7be2232784d45928013be63068f3c9dd300ec6ce4ee38c164f4a6f0c7df1bc13b6e10895c69db30d14ad84ed38a5a4e324acd5e912b13b3e2758e149d1f00ec9b84e85807a4dc26ddc0391b7539c630593d49cdb088cad64e6582fe54a2729c58129ad25262d989489c9b0eec9e2481f8082207a723c3832881390610795029c7f0894a9848f5846223d2451c7f1114538ee06b945487471fe41d14e358b7a4e02718ce311c6a28d41bf89ba9c6b0e041c2899e9c6328845278383134112ce27184b29c5f0254716c6710515385630c83f69c0b156c2294dfd8e3656526f5c6370c721f6a07ec63d01f937862978f109bbf1c1418d4dd9851e3c5a6eac1870ad9371e10f85d09b7307dc0f781ce9b5301ac1044da78b82035c1044d85846a0fac32393e09b0716cc2db8cde9aff1a0405785a108a5356635086069aa71b4c37f4d4b815a158c2294d438fe61d3a69ec5bd2b1134c610e83dc8bd3135c27784ed0bd23b3a688cb67093e2e02267c20f2a7112ce01e94c688871b1416f411f899e192c08f84b31a2234c46c5964308861f5c3e285c10c9656e47778d3d1e4d34c668884b327be133c3eb87c50b82192c6988d852c8656e42218ee91e2a34f635d84810d62325a698c4cf1a22192c27f96132ab134ae6e780789a4311d47994d11988e12ca5d9c4ff2c0523ae1a4817090332f242968bca8bd34f7c75844b3823e133c1fd864b085d047e08f85e91d92047c2f485bd0b82192c25996431af2116c9f78eaa8967047c2f48df10c22133c25993d5121e215c01e82408bd323ac40c8623085212cc22184cf040e07d49b380f117661204adc85e91b052ece69b85bb0b8233dc64a8b03115e039c25589071aca184432a48eb8c46192cb2188eb26ce366a475c64b2c862064259860b099e4f54483890f115e215c67b8481176623ac6b24bb38c1659246fc88eb806a4dc240cc6230852192c40c964326ce344240cc429099e110c3258d532c261ac410385bb03ea170464b8cc90902128469e8b172c9203c22f4c0e71581140e7978b748967047c25988190a0617a421488eb05fe3792475c27505fe34922f4c4b31be209d42f48d309033192cb218db902c635c46908e848a07047c25984430a0620646238df09033047c13a85e9188e34c2281c5030c2209d401e93df103210a47588e8f1af203e46d448199a8603e4695450383ea07f408a81cd040e37c46f58d650852067c68b80f10a0512ce13982772c6237c208fc64b0c1e12cc40c88eb1766047c1398deb1aca590c01c819f088603e4a68411f9766206425984cf1a96183c221803f01f20fdc456883b10ae4dc408f4d4b8c96590c6b28d9b008236725d9c4b30c9635fc5d98d4b1b4e35fc40c84b30c1e110c01f80f907ee22b441d885726e235626d3c1611b712ece267860f0c9600dc5d996431b8e35925d9c037099e183c2218bb29a97183c3258d111a2e590c01c8d4a9aff23ac13988190966183c3258d652c8600e422180f907ee22b441d8d59823216ec2de8195090e35fa475cd5905fe23aa6bfcd6503423812475c64b1ab2058c6dc803f0c1e110c1fb88ad1076206407c88eb096635fc13a816b1a5734ac6d48d109aff03e401f811f9aca047c6f54d59896635c423d8e8491d712cc307864b11d601046ac8d711a96590a6acc8eb0082183c32581631b72352e2218dde91d712cc4758d649767501c1fb48eb91d6379208fc19f023d23ae267860f0c96590c01c844307ee22b4413816b10ce345a40cc4b30c1e4f7c3258d852c8600e422183f7115a215c40c8e7b11d637f4325964300724dc2475d3df1bfa09d45d948198c96590c01c860f08860fdc4568857103209cc6fe481980724dc46fe44b3899e183c9ef84b311d6110c01f83f7115a215c40c96571bf9206626784b311d600fc307844307ee22b442b93df1a9620646fe4d4b9cf62ece0b58d4291d7183c3258db9276a058c6fe8e7b008209cc9b88e412c5d12ce25984cf0c1e1f142df81f50b7a192c6a58db902c60c0c17d8e111d0a0f74736804104e62ecc36580ff26e223ac19b84408967192c25981631b72352e3078d4a8967183c32584b31a4209cc13b8d1702c236e46a5c443299d34863eb87c50b7617043258de504ea349407681610d7636e435884431a37))) (q (ReplayFast.packedGroup 6 0x1f643eb87d101d603bc15082c7086659c431f8543293e22342d396ef176a3e6c4e796f50c0e50449c196772d1e19b4a35832f00a20becb8d97251e1a3df2b92c07f104e243cb949135231646243178ee2ae375c9cb8d94212a525cb47f286b11fc52ed63e183ad0f961e943ec87d705ea0c040ab82090ac62ed4b7bd7292ded3dce07c84e129053c36b958f7b1ee63e1c7c08f771eea08bc3178f0cae375c9cb8d972d1f715bde8c5961f88b646025dad727176a5cb47b38fe51f923f6c7d68fa327225bda5dac0351dbe4f1c42693952e4a46fc8f491d12c3e47da4e5cbb513b6085c4e55731ad7e5cec37c9663017e4e5cb98573b875a5ce63e587c30f4121ae47f886aae6f0c34b9ac31f0615511626f9444ae6700d403c8815278d5cbe62387a0a27b3b7cb84861b1f8718449b04f9ba27a3e3c7c38f7304da3de27c7cf8f04e609947cd4f8f9f1e3f0a89ed72f04ee09ac138913cae63097c219572fa3c644c41379166a3c709d413391e2938327844e0833713955cb622b846d1fd95cae30a860f23655ca622b846d23355c9e30886170c3a4c12b92c46d2e47115c90357218c824f5a7c7c2691f1d5c7e31782691c2d5c76b8e84f709c24a4ab8ed27b09c649c2b8dcedf23ca11b48ee547380ba08bc04d94729ed35c6c7b38f6909be3dc2b8dd71b09ee13847fa571b9fce138c7ee571989c24692b8bd189226a09bc7be4f8d9f5209a47c657158d861bbab89d7131fa63dec1348f90ae275c4c8bc826f22655c4e133827523e15c468c190ad09c64632b84c2672e115c3e5d5837f167d477e7df916304ce477a5a4c7cb0f861e845a486f729295bc61bf96f0aa5354a45f249df976e2cf41bf8ba8939f273c4ec89df0a5e273c4ec89c7132252bc4e1570d8d424f0cb51570bae1609bc13a912eae17452c13391c6ae13015cb83c6172d355c169c18174ae07134c2758ff4a6834d0497d930909aa4bca9a0d34109a613ac9a65341a6b2137c9a0520380b2015c90156c78dba5b1ab80c03d1ecd5bfe30b9370adfb0c143ce8308adf718540bb4f0d86b23c32b7cc6fd0c495bde04d8778adeb1f2c3e187a116921bdc6ac567bad6259eab79c1ab2aae53ba9f1c54327c559ee11080f12dbe59eab78c17b032d5bbe3e587c3072e3c5c2d387a4addb418422e9288add7042c26456e9a22a137c87d4c3599ba562c61a56e78fde0f4ab48c7032d215b963f786b4adc71be43a856e18fde1ad449294eeadbf07bc0ff80f08a0f1c0c28352bda57a11ac22c92aaa57b4af422b92b098c30fac1f4843096af31841c0838516ad3186630837f17195b763ae817d0b0e1552a8bd5170f1d31961d687cb0f861e84b5f86f70d4d2e4625295fa96b72e441c0838516b52e465c8837f18c958b6b16830cad6b14fc9d4559187624f2aa19caa916012b963ec87d70cf60a74b5a80a70411077e0ef836495571b9c297858b2b21119ea19942f08ce11f423c92e884ab017412a4aa995522aac1c18ae490e721cc44256db80860312b6cc59b0b0a165c66356d78afa23f2554c381070a2aa2b6ac49d19595b4eb0095b6ada30e4c1bc56cf92021e22b66c4a515f95b2e2b885a6ad931f2cb4a96bf292956062a19580ad8f044426656c58256514ab16c3932c595b0e1d596c182560c32b3fc2e32cfe0ddab5fc3ad16915af600b802501895aee2058072968b00445a256b98756049c0e6564b8f961f44b2556b7a16200ec80b54a38fb21f5cb4c94a32d6b02acb4c56b3808200f487c56b18bf6180435556af8fd60f3ab38c3eb2ce15ab65af8c4107063222b55c37f18995aa6344935ead4f18fc20c56a588c643fab38c3ed2ce25a8e06b8490ad431fa43f58c84ad3f126c5b454418fd65102b4ec0d300e55a6e01a8822903b00d440e823aad0701b4b4156998cf60a72b4bcc8d16c20e0c6215695875a1bdca3f569380360a72a64d4c9094a126c63556918e0a30c28a3d1470d1559c62fc9670ad071f643e587d70f865a0ab47c67908a15a36050809f04115a2e2538499157d5a26008801301c55a1e21984390a861062b42c5432b255a0ea2b8262acef4e0cb3b802cad030b8c77d967f83ee0cb2523ca47093228f29f3c59327ce3b6ab3ec2151bc14f4e1ca82eb27a559ee0b69679824a04b4ae65677824a05b2b2dc3452cb559d678b85a6923b083c1c2891d2c02597a47ec5b91cca1d8447e556985d655a2b39d5e5112d58f62cc963cace317fc355566f8a8e572ab36c2e306ed59ae11a8239065559a6af2875f0706599e4a2878caccb16dc729875d11fb238c47e56638c6e19aa6acc6a51ab159861758376acbf1f7c3738732a233446426990feacbb08e41f786dd0c0d596e173951c8f5b1f0c3e886f5068e1d4a39cc76102fe155239ac7390f5a1cd2409c187099904e609c8812acb30e043af96578dce1e32b2ac0e30411594e1088aaaac2f148cb0b851cac9715c40fb8524ac8b1d740be963d8f1a545ea8b81aa959f2b3c24c8ad297f3129c24e8bf8ac6f008c00e80e2ac6314ec2eb562f85c64f220a5c14b0661142609b8508ac531f0c3e89628a7cf4f9c2e34dcf80b258246e7807aac5b0bbc18456298a8e1d3ab10c593070a228ab0bc1450999584e0fb8330901b01ec408880cac0b15bc2b4818b289157ee659849919dd57a6a2f942aab8f18b470b53d980b2) (q (ReplayFast.packedGroup 6 0x3c4a25bc5b50b6e1b0c25b4e138082383a6e9c1c7039636bc75d8e8c9b3f1b0c68285f30be216d42db84bf096e03cc07c84d51b5e3adc02481c7005a031409e815d1b4d355e72f93f11c4d208e052802c897312e4be48ecc897312e4b0d97cb1b3d12e67728d571e7e208c6e98f011e3212e47958e132c1101ee073807a9c275f0470944b98b6e16cc26b853309723cd646188d69e035f5c2f68f4308ea11c422d8d9f1e6a18a478057d7af964d9c6cf4ee5808e4e5c79f88231ba617b47a1847508e2116c6cf8f351e0218a47728f18afab03b40624ee58852107c7958ee509ae0d6c70c84b8afa7027c052939a86b716e42db835aafa309cc74244b98b6a16dc07c84b8ac1316dc214841b1aae582477257cf820e00b2be6c54929f9230640085ce9047230478088231c25230622d8f4290475f34be58d9f10460294be48ecd009a16e42d981c70e5603147a18f3f01ca1ac420f84ad1aae5efc46057cb88ea3d0a411cee52f923b3405297cb1046071cbe6cf3508e23d0abe5c04d0c124e5a411d7c91d9a0134062882301da355a411d7c91d9a013402c882304ea1cac79f57c988da3d0abe3c61d1dbd593e133964eaf8b1b2c16f57c38abe133426487132b2501ee018807a904700d406280e510455f0645c97bf90ae5942bdec7830c261a2a16ec265062208ec3a3884d0bc60b72bddc3c10e221f6a6d2c0af1b494dae9b58262af73242c32957b78e2e148aaf9c61b2be55ed636c86d50fb55ece38987db0db21492bd8c4db2305467e26f919ea75b4eb4b2f57af8c7a0982bd6c6cf0d9a1f6ab69c2130fd65b4c1e948c98d8a03fc22188c9097553369e187710d020de273fc6690d753166670838118b139f61bb81130ee61db426340cf819e5332386ce7f1cfa0822385c70d0e16181a94dc7ff06a25e6a946d28d2536137c93957ab869a4d8abd4c70f2f4f101ca1197a583fe1252bd1c6691cd55e863a2874b0f415e7e29d979d880e10dabcdc3a11a615e66330866727c100960128452af2f0abc6ff82691e3d0206387852280ff0204000807eaf2b1ff42a385ceaf27190c3ed57918252048c1e180dd0412060ca89578f846a0b0abc6c21307a15e2e09f816caf1300f4b059370a5e34bfc26e92f0aa0b084ca8280e8af0f1a4c47c574bae964c1abc2c6d305dd0c6e1d0834f1a61077e44d88971106222c0ef831aaf07088c1ee57818f961efc35d43a784460e9ca25577f875a1e9a331c6630cbe4f82b95c1150615198e3e587bf0cca1aea32ec6630cba4f8208fc11f0a095c96112854b02431ff49d4411b8242001408d4d19845a099c02b8d1904752cde1c08b36a11b0fac84655bf815e38ccadf802cad5b2ce45de838317492e3e1c08b8e96af2d5cb5644b38c3612ca75dc6131d753b4e2ba8ed2ad430a54b9256958c3a5caab37c7e72d411d8e3b19694aad31dccab44ecf806e3b3a747c6171d1d596e3fe966eabfb1c54b2d53d38eda4f4aabfc71b2afd51963239464ab370e74acd44b587ce12d2242c5b90909019e07c95fc80c7019c031505788ea116c82b577da3f609948c2508d8c7e181a837d06f21195deebbd846d08ea414abbdd27908de4182937c45b24dd5de613682732275479e8f3826922d55dde8f0929d04d24592bbac23705495dce430889aa5d329f454484b114d94236846845d08de4ba2846d07908ae4232bb8d1f322f609a496a46ab82a6082231bc6370d555dbe4388e4c939f023c4e7576d92a652d427684d3223547b696691ed04d245d2bb5c0652e415da62c2859119855d4e2719070ae974d2c270912aae4b0634b6850e98d8643a2b8cd7252e3242e2b92c4df09ee42bab58d2d723ea09a48be5679a3d245b413492b2ace342b485e826921f9528e823903504d24292813d03f204e09a483b53fda6ba46c4134921490f721ecba94efb875a51fa4e7c2cf139d2e7619b8b9c939f273c1638efb294530deba58335067630da77dc9cf058e4ff41d689cf054a1f2c3e187a105ea08841638efaa7fb0884b6f967127fa03c40b796b12cf13e667cc972504ea099c90946418c820972bb3c28f2da1249649296e6aecb47b47e7826722e9303e8ed8fb704ce456a5a5cb4b06fe303abb1cb6906fe3122bb0c3372cf72e641bf8b34a94759c49fe967a9df7055ca5183fd1df55d7e1a282eeae1f5c3c5dc575d96760dfc5d3575ba9664842bacd75b22d25d647c4575baeb65d641328f9caeb73f1413391e4aeb309c4135913eaeaf3fdc7cb82691f055d56118809511ce03dc1f1805d1a313e96a058fa4aea72f1424c8bdea0df116c23a846d20dd5d4623a845b210d5d3e24d8cae9e1b3c3490b91b304ce400a786cf0d1f1209a47ce4f0d84ea3c32ba6c2f5060250a477d4925924a5b92ba5cc8706723062ba4cbb7173e0cdc5f05747842e084459c574589ae13a49a4511589de139c26a9114ae8713bc7b34ff589e213647fa4f999f323e141348ffcae8340c41339042ae7f09c413391e6ae7b09ac8a0573b9e9609a47ae5731a06209bc80f5725a35a09bc89d571ba706526ab77c815047554b6364861d008254b2b5fc4d32349273e16789cea1b3466413791369e1b44fc13791b2976b435487084df21b1273eb5f973b0df2598c05f939708725cc43e183ad0f961e94b5f973b0df2598c05f93970dee030405c82cb01ca) (ReplayFast.packedGroup 6 0x23fc9c788bd120e12b4329847501ca08cc32a88499d5e3aa46bb80a52f8108ce306864b0caa3aa46bb855b0c525b1c79f866d1cbe1b8c11988488cab10a49b38d0e8a6312e448b846d0caa14c446c84711ac514c62db85b31d6e3abc39284d51aae14c246cc655122e1ac429b84b90b7216cc22d88d91e0e3bb4a718dc109c612dc46288c31176249c2568ebb08ea039474c8d89039624a602580a50189236629b84b911b213bc26a94e31b79236625c8725122e1ac43068dc311b6236448589290ca617843764d639e3a3c2c26a8d628cab245c6cf845b097211b423884751b463aa475e8d770ab618a42fe945f1b5e19546f74da3922e11d435884b90c1a3b9429b93669b3f245c23685371d6e11d49b38d889afb1ff42e74d69808e4e5a6b1cf1d1e16370c6abcf35096d3526a7c8b1c9a8337142778f1c9a2b139c27a8dc09a1f343c6be8d631ad25942604c4731b31245e48b8537097216dc2d994e31b9a3024792872509de14c446b88df115e215c1ad8ee1272e107c0178e0f2c7e3542604d3670852383c6e78d9901ce354248bcec708de3b1c25c860d122e384c7804917922e115c77e491788d610ec789864b1e623b342ad85fd28be52f46e649138b7216d42db85b319aa101c65348bf8fee572a32ac60d09de00f46e188d711be2364457885712520d6cbe8937106823a8c73a82691aad177e3fb85ce8a6f367c2f68609097216cc6e98e9d0a6e1ac448b845b1812177c6fb93c30c5237ec1518de90f0619540e3859f0b42368c2718ccc8cab116c6fb80a5009616e42d980c5054203946ee84ad0ce222ec48997bc8bbf182474e8537181209d4b2885370d62116c74e804b0c1216e42d9884d10aa214442788af118622fc9ed938b06b612b432d865501ca1c942ef8d151da2106c7764d158bda18240528629018a072c34597bd0dce12dc74a4c098d6211c470182752ca2214442793db271619542ef82a32f7a3a6a48bcd9f0c4212e46e98c09122e1c942938e9d0a6e02c42dc81e30f62345440093ff0d76173ca4387d10f961a742b982a30e9e1e8465b8b6d18de1e0c0cb4d158972367c6e98c09122e1c943108d151a7716e42db85b3193e360c34e8d298ff61aea68ac4b91b3e374c60489170e4a149c29b8e9d0c4217b42dc85b31a2a107c6948caf0d3a515435d81ff2bb934a63fd870f0e9d345621b8407279e116c69d49179ba612e439285271b3e14dc3588e9d0c4217ac2dc85b70b66245c68a8cdd2f3a32b268ac04b086e3454b14965b02421ff40f8821f0e9e03145a2870f014a583268ac5b90b6e32ccbcf8ce2922f12e430485ed1b3e374c74e85371a2a1c9429386b1009617cc2f8847108b634a477882a31d221e0c6a080a31caa19c43458917122623fc9c586e91a8b17843294d4181da0a8c7488783018a0a840e38e551b6e19c4a9c88e69a53012c2d980a5278634a407680c505464a546e38e9b0f0633c2694d3c3014a012c3148d290b3e5f52694c5b70b66337420f97ca9a2b1ac402585b301da11c422d8e031bee0a8c05293c31bd203143c1859f0b4233c2604cc091c0210a468a4c098bda3a7429b804b181234a46a280ed08e2116c78e8eed054602943148e99018a3c1c3c18195038e12cc6e04d298a6e3a742f985f10bda10a4694835b1ded34a602585b50b6e22d49c7847108b6352469d80a5279e18a4ab18d41005a1b0c07984be98131ac402580b10f7616e40ee81e90b663b5c1fd835b116622bc45e8907095a3824738847108b60394074842904d2352469d882f054602949e793c310e234a4062959f0b420acc3c18c089daf3b5c2148ef7883634d276bcd45083e3b5a704c5b90b6612b4238845b01ca3c7477680a5278618a40628f070b3e071c66484e31b8114de70785371dee3c9229bc53711ae237c457885706b63b84b288e089def383c304842908363544770803504ea0d6c724ce49117114de39285b70b6614da6e7c5b70852106c6a88ee1006a09d46e74dc38b6e16cc6e1407f81ce09d49db8855104a01fa772cee51ac53a7674e8e0f08ea358a74ec6091d3a36643588ee59dca343c01a82752dfe213442788af27160d6c32d8d7d0e4a106c6c44ee5883e10a46be8d890c5a0d6c39288af2c8d3a7630493b708ea2134457835b1dc23a7420f82751aa13a7642688af06b63b8442a8825083e3544073807e9c13107c6a84dd39b3e18846e98d930c4211d479c4dd39b3e18847048f390bda12e46e9819508e2116c7968ef70c52071c0e58f0f1b923a743c184b29ba7367c02586211c123ce42f584b91ba6029422d8ef69ba73ce42dc85b7018a039416380ed1a9a503489e884d1c8622bc9eb946500a23c626cfc5ed09723b94b048ec708ea116c6bb8ea9014a18a49e793c31d5e158c6cf88cb1186215c4938dd31bde239c6d78049018a03b4a068d2eaf83374c25b80c509c65f02bebc7292be55f2e9c1851eaf93172435d57c1809236bab04cee51d7a53962388ec69ad335a41ad4d07809216c406280a5013e028468394e4a97b13dc79f4f438ab6115c77b4ee59dca12e279fc5b90b6a16dc2d98c931972330c203853b085d3b962368ee49e57215c1214ee58c12383c0208f011dc93c662008edc9dcb11ac7724f0189be3c02772c46f08ae3b92780c3f7297a12da772c5ed1d9b3cc46cc8efd0c52))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc25f82330a3234541f4808329c6370420e848f2d4612443e88db703fe508c28c869d0b6e16cc2548cdc9b833c842778dc89b7b1f0c2474db78b6e16cc4c18b1d080e13046f44d41897214dc25f94e31b6d34569cb804d1a2a35042ad8db79b6e13bc2718f069b6f370426a8dbc8a3312fc6fb85191dda116c79245198b7216cc64a84b909de14dc28c8df726ce538c6ae845d1b6d37de2dc85b31bee3252701c18b005937de28c8df70b7216cc52c8a570b6e327c11984bf010614dc25c8e091e4210dc26a840f081a380c7874e098a6e14642dc85b314b2295c2db8c9f046612fc25c8e091c1e38847014e0f8b6e16cc2dc94ad193d382628c841d0b7216cc2db8c9f097e2faa701c4c30982156c303844b005a013468a8d408a3316cc2dc8233097e12e464a85191bdf37bc27584e709aa3af42ad8eae9bdf3adc26f84f11e0e156c78e45198b7216cc25c84bf1bee32546f7851919621b9c6578e0186a605ca28cc4bf1bde16e42d98537046637dc21c84310c7616dc64f8a5914ae380426086070a2e14642d8816f03e608847094def8b7216cc52c84bf1bee10c421c863b14ae14dc2db8c9f0466380428b84b90ed6380c0c7856f1c1232c47078dee9c4f16e42d885b302ea511c0f98e13961224242548cac9c1f1fcc1a987529c1315cc08a85b90b6632542db8c9f03c607743738caf0cd232b4095835316d24f9463583852de5380e2dc85b314b212fc6fb843114ae16dc64f82331c02130c2078dfa9c0316e42d984b90a6e12fc1198df7087210c431d85b7193e103c64a8a5714b21dac6978571031e062c6fdc12d005937de25c8537010612fc6b485b90b66325448984251bed244e4898f209bef16e42d98c950b6e327c0a084b90a6e12fc6b4842f0b6e16cc2dc8c9f0a460204a3e87c9195e1b9c6588def9df619aa6f4cd59091e125422281ff2f6e181a6eec1f9091615c26c6c51f0a3a07fc3e884949973086c9fd479f844a175a012c0250c0d08ce2da85b70f3e08cc65c956719b532e63cf85b70b6a08cc25c949f0ffa33643738cb8846712fc3cf84b91b1a101c6ee97250465377625f879f1ba71fdca4e4d8d844a04849d487c10f861fdc29197a5046533a61c28c93816a065a119c5b90b6a08cc649491389d63b023cfc5b30b6a330c2d985b50b72329c489959f180612fc2db8cd51bfa30cc29b84b90f3e33a42548b252d46035c24a87d10cf2148c229968300264e5c5ed82471c7213ac713479f922616e42da85b3194e16dc66a869d28aa123cbd481ff0152114c67594230cfa1b9c3e08ced0f3e1e841d785a6897f16d42db85b30a9212fc2a18cd49a5f34bc75784f71b7934be26f8d8c9177123c24887d110b307fc29244bf897e020c25c88591a5e22ec6e7c48f09221f2c6e1c1f90ae134be42c84bf1a5e123c25f88591a5e5a8c1f785490a6e16cc34e8da30982356454784a91305368e2db85b31b463372697cd2f010612e4210841b1d8213c47a18f2c9b4716dc2d996a31b3f12a458e4d938ece15c26c6c4e31b5d358e2b4856b0f9656126abc1912a4535362db8d3b8a86327a69ac5b50b66330a697c537097e152469785b90b6a16cc64a8a69198629ac2038cab2c9613046ac4d2f8a92343e2db85b3197514c62dc85b70a61341e58884a9197908ce2dc85b5046532ae247939b0a1a104c0fc876b0ae132a6b25848e8ed71dac3b78606922f1a749cd48a58d123cc225fc4bf114a109c46cc8b5117b3af42368f30916b11aca7248a5810614dc796846b08e63b04a6f8d9290b316dc2a185b90b66152464f484981ae1252298cc9119461b9c65244bf897214dc04188590ab614c421384bf1d5e11b478944bf8972020c42c855b117614dc298842d084e16d42db86c3114a22f445c88b5104e23fc9c784b7097e137c00280091a5e01e421d80e501ce212476348a59d46229469a48bd8b7216dc1ff84010bb2000402c8f011a5d14c645d85b90b6e3b74787853108523b0430c84df1e0212dc00088bc8a633c3c45d8edd0b7216dc2198d4d0a62016425b88bd9c32100245dc41b084610846a68ec11e1e229601b86191e0121662a185b50b6e16cc2a48cd48e272c8c3738b2089131f4424485248a2b145424582088cab22b442b88a5118613dc25b88e71bf514c6a7184271e1e138c6e445138c721c4c303423399521b9c6554083897216c432589170d6211b429882330caa368c682845b08ea3aa46bb80a5095a3abc04188590a2622ec33e86790fb6172420385b90b6216cc656854112123254ad486e7196122ee20393ce90b33aa405284ad1d5e21649e793c3091216dc2d988bb1976337469d86bb0dce1fd467048bb8b6e172c2e4859f1a0e1aec6d784e3197921662dc85b70b6617d433c8859088a106464f859f168921662da85b70b663354be48cd6895b14342ad8e050bfa131a041c46d0d62039430685b90b66020c46288bb0959020e36180e5014a0fac2da85b7096e12fc271800901e603fc6d78e5f009208e401680831bde01c469788591c4d22ce15a94648cab08cc298841b122e11b475e8471122d08ce48b846d046619542388ebc8cab245c119853706b711c423a939700963632119c531122e11b429b82331d4611d432a4233922e1ac422d8531097211b430685370b7216cc1f1862d06b622d445988af1162) (ReplayFast.packedGroup 6 0x1464a6f9397008e32e458e84a919ba1a7435d97ad083a081424a45198b6a16cc2db818b19aa020c36886cf1ab6111c36684c519c229e453d85b10a6e146434e848d19ba12a43448b1d0a62300610d9398898b16d42d985b70316335404185b10ece309461985a1098a08cc600939b091e081406b8ddd2f5a512400a8e93272e41ba600c5b70b66309453c8a7b2de913162db85b3031616d466a8083184a30cc53c8a7b0b62158c26286230c3e14dca1b8cdd09523004a088b1c898b16d42d985b7031633542228083184a1d9c53c8a7b0dee5bd430384c529be300466e865f0d7513162da85b30b6e33542d88537098a37ac32186bb092a337406b8d9e989b020c6e6847508da35746238dae986716d42d985b719aa1d9c3d24c258b6a16cc2db8cd50ece020c3ce8c2511b2302631194df06b630247984c25ac0a1b446b14c0383221dcc1bb435586aa5e0a25cd49f0b6e062c2d984b916fe360c04186f906a633842cc8c03184a0e14bc18c7e984b062ca4f8d830b6616dc25c8b7f01061be46708599180616bc74d4c038b6e16cc04186f919c21b7c3da87b106fa1e344a788a11c820e7c63f44b9a93e16cc0c585b71b0629e453d80830dbe1ed40ee87b10df2338437d86f52536356463f84b9118b23144a788a107a130062db85b3095235225fdcf1309c23b1a462c5950f1912e62db85b314f229ec2da8cd506fa316478b82970e16075a0c5c4b903e207fc0c588c52d6a16d42d98ceb17b71c3c2a09422918b062c25c81ff03e2020c36f87b90b6a07743d885b30e3e23142038b6d17b6149ca118d8d0d9a2f1caf586ff0c9605c41d18333124a320a5edc5b30b6a12e40c588c5080e0384601820503e207e42d88543295a37f49b58c331c72091c5ed4bc7885e35a421b4b6d8c46187c2a1842e96cb187c35d48c5897207c4b5a418b897207c4b5a818a916b11bc6cc418b8972062c2b288b50a1e21cc247855b0e1e1c6c10285b101065eb404186df0f7207743d885b3118a005c2f98a930e2628549cb83a3085e29143258337124b0f4c489d6010e6123161f680830f5a37a245ec0831e3a11ac2398eb71b12188ca6f48b5831612e42b288730a863632439c7c90a2e37722b2c20503fe16c43ed84070a4a159424747ad8c462362389c5f30c0a1bfa32acac709522f7a313c44707da4e1401684c3091113162d888b5098a14de682846d1a1514c67898ec709c211bc6e680491b3114662d884c58fb6158445e44c18c3e1bfa209c6a50826125225fc6d1285512e60c58407092912de7638f2509a61394789855b1e610d4623686b11d8108ce041862303cf131477e84571d8d062e3e895808107062c25f949d031612fca7e84bf0466062c1a887f710024ffc04187bb0b7207742cf81e718ce326c64b8b650d1212da0f3c2330316167c2b983510fee20043fe87bf097e4ffc25c87bb0b72078c0f381e90f621464260868908ea31c465b8b6f032e0df41bf8c4d03220ddc1718f171bb20b54612828117f60cdc6ef8873056113062dc84b903161ff43fb83511002146425f93ff010613046388cb7178e1eec0ee833b124913062dc84b903161ff43fb83510466200428c859f097e4ffc04184c08a3332d43738cb2898b116c2368ea889831eec2dc81dd0dce1a246378b6d096f0e14b70435186a212fc249c7c30f825e9a1ffc5f70bf6104c6f44351831608cc25f84b90b7216dc1a883ff0f861ff440087f71946339c67184a90d122c8411384930ba2156c7898cbf1e490ffe25f949d03150d460c58233097e14dc25c85b90b6e0ffc25b86e706a2173c9d4859d03e23294260939a86a312e425b86e707fe062c11984bf0a6e16e42db88010fee32941a88493098334546f744b78b7216dc648823303160ffc25f93ff010612e43da81e303ba1ec42db8c73293a20043fb8cbd198212a43448b1101ae089c24984950ba2156c2b9859f1e723c945b8841d084a0e147638d512a2e195476743ff8e3e062c11984bf097216dc3e185cf2b961674298869d1a0e0d4638f86e70e260d2e2548ce4831708cc25f80830a6e12e42db85b30a320ffc25b89131bde062c1f784c1080e102453c84cb0ed6189c9cd869d1ab23374262834b19be1b9c67089cf095236da1a5c4070b6e16cc34e87c30fa237bc9b48c0114f21094205875317aa51941a894b3048e30c4198834b03de0b4ca9093fa86a316dc2d98c0117aa1eb41a882fd186231fcab482472f42316471148b186aa0b4a313c6270a32036c2db85b30982101c53c818b07de102c0838dfa8c4f12fc0ff81f1096e130425c808307fe244c212816e8983146425c84bf04660ffc25b8def091e12443e8869d03fe508c6d1418b897212fc11983ff096e37bc28c8dcf097212fc11983ff096e37bc28c8d2f0106244c29b85b70b660fac203840b0812109453c876b1bba15c49cd818f03161a740168cdd00920ff46cf44b78a3216dc2d984b70982146425f85b70b6622c2260c519046612fc29b85b70b660fbc26085190b6e16cc25b43ff8a3208cc25f85370b6e16cc6a083ff096e0fa42db85b3098332ec2608a691bd10ffe2db85b3097e14640418d4109720ffc313841d1163363465d46278b6e16cc21b84b7880e32ea1ffc5b90b6e107c215959f1dba3c3c25b88c511620ffc46386272a16390a6a0cd410972)) (q (ReplayFast.packedGroup 6 0x5b922b2c5b90b66021404185b5194e0d2c2d082270dfe16dc64f83ff8e1e5a120f4c0750b7216cc04280830b6a329c1a585a1196215cc36f87b50f620ffc236846f0f12253441981e9011e2c220f4c1dd03d203a21ffc5b90b66021404185b5194e0d2c2d082270bfa1bfc2db8c9f0e1e1dbc28a85b11a0a023c58484a9195a1a641ff87da8a6316e42d980851a99027623a809c8a2b02142dc85b50b66329c1a585a1044e16dc64f8083272e004c28a85410dfe17f436786d108a2356a28ac227010a16e42d99397008e020ca6e85b7193e12e60a08489843205ba1a5c8d9044e4d9c04188d929ba16e42d980850b6a329c0c38219039d089e11980830c4617b404293cf044e020c31184b8844f366404ec46d1aed022eac1878c810b021404584930139062eb1e837716ad02760c585b7069616cc53c8a7b044e027404287c301060ffc66e84a9163a035ca8643ff8ff61fd437f418b869616dc2d980850106188c113808b0c3e23643cb842f0466122c2238a7914f61f1c3e185af197612dc23a846d1aee030c0e193832921022e04180850e820d2c113809d0b6216dc2d9818b0fea200c37f8623046623642ad85630b5e022c0958cbb18fe31345fd847508da35dc1d582a11d1a3c5c62c418b810602143a0834b044e02742d885b70b660ffc3cb85af1ada201c38986ff0be2188c119855b088e0d3c095808b1976337467084a90d122c74298808f2e35022e3e187c10116062a1ffc8d9010a089cac38c0901050d2e2a48627044e021440287f710021ff404e80830b6e1bfc311861f046623642cf834b198233941a8c351096d0d2e04188d90ab61b7c3da81e303ba1ec42db834b096e1a242368b8119023abc75b838509ae58f21a5c8d90ab616dc65e8439011e1452113c085069620142448227013a16d42db87ad06660ffa1a5c0850b6a16cc2db834b19a91226113871f013a021404186df0f7216d40ee87b10b6e16cc2448cd5080e124c293873316da24fc37f88a107a61fe46414489844e16dc04288010b6a216466b880518fa159404184890c3e3ce43288bd290b314fc313c4930109159604186df0f7207743d886b11249122604287f7044e1c7c04e86ff01050ffe3e0853f02820894af48170844f0214113834b8f825602113c5b50b6e16cc66a87fd19b102f611385d0813b021404186df0da602f41a587fd0fee20141ff85270a7e1f043dc85b503ba1ec42db8cdb18fa3364244809d0b6e16d42b28c7c87ff02141a588050fee1ff405e80830da61f0436f87b50b6a07743d885b707fe336c63e8cd929fa15cc24484130acb0ccc19b951d185d12262da85b706fa0e141c08b7d26da315a209c78d2a665aba1ffc08501061b443e0942a869716cc05e85b5010a1f043e180830da216dc66a8407031502f604186d1010a1f0c3df87c10b6e16cc24480bd0ada37540fb83ff0696148445e8cbb16fe165c78584d709a63714a6e8ebc869702143df87c301061b4405e856d03f20d2c24a43ff810a1efc3e180830da202f42b681ed03f212542e8834b8836236205ec08501061e5c3df87c30da2122422386050c061ed40ee87b10b6e16cc1ff834b0b5e189c24a856519ba104c2548741163a201c10d94f9011e102c1a780bd2ced15966708cbb0dbe15921a5c0850b920d2a313c0d707fe021404187970dbe1ed40ee87b10b6e16cc65d8ce10b5e2c742548cdd0acb200c63f93d318b22312244c48f1bba4e6a209c5b70b6633746708cbb0da235b434484130ae10d2e1ff808501061e5c2b986d10f86078c3d885b7100220142cf8489091e125406b834b0a2a32045c08ce9163d145604185b709521a242098b1086970d2c5914489810a020c3cb88010b9a167c40283ff0da2181430185f70f8e1f0c3df85b10b6e37749cd8563088e0824afe9383025a02340b982ff279a534421c85150aca1ac43448489198115962db84131e1a2f2228acc81170233945eb83852e25122636894dd083a372479084d71e1d104e25b8f251e26537426b8dcc87ff021404186d10f861efc3e085b1031637749cd85632856022e3cb87c70b92022c2d7418b90b21252045c2190a2902160418b65010a1b4404584071175022ea4f818b0b6a16cc6618083010a1b445b2949f0316022c0a0848881171b3436985b10b665eb40eb83c1055e38dc67e8cff189e309c1ac83111a060bfc680408596ca527c0c585b3180221cc1ff8a69010a356465584450c0e1c5c2b28412810b16cca4f818b010629a46008b650c46187ca1b8cc9046612a458a80d7080e10cc24a80850116189a1ffcb6501060ffc311861f2ac10ffe5b28c0110e6527c0c585b10b6629a41ff487387de0fb41f58ca887ff35641ff8de90ed6181c222939b040a21cc3ed4c01a93e062c69a4b65a93e062c68748a58b3a519a3d6cc7d06762f4a28cc94b098b24dcb2f44b988ea11bc763418ba93e12e438f818b010616d42db85b319aa131428c88a516fe2d943d686fe96cb1b3c3688dd4914b16dc2d98ce10b62166468488a50d3a5eb45b286fe914b16dc2d98ce1114a337228cc18b0b6e16cc2628ce114f229ec2da8cd5010616c428c86230c3e50dc66e85af1ada08cc29b84a90d12111c2ad8b1d0a62035c60045198106131425c871f0dfe1b4436785730b6a16cc2db818b19aa16c42d78d6d1ab6) (q (ReplayFast.packedGroup 6 0x39cc6d68265033e03e4b05823a833b024c1ac8e5d00ee37b401d83c1077e589475682af0c361014361884d10aa214c43c883911fe22246dd8dad05e639cc13285651d6a067412787271d7e10b42108d2d1d4218ccacb424f9a7e0cfa0cecded01260d6472e807707820efcb128ead0076101442a88391b7636b41798e73055e099442988ff109a4e54361861b07ce376c11785cf033a211c127828a833b0f0c1de82851725024e6f683bf07820b6c72e962500ee3ab401d809305e60bd421f8dad1d96215441c8dba81270f041df82db1cba589475683e71bda01dc01d8ddb055e08bc68283b31ce6099411d884d10aa214c9ca882d11220a1c14682ab055219d416e824d062a0c4c40b809301e60bbc3698ecb070e06740f588fb07921df41c44387871602dc1c3877d0426517216ecded055e39cc13283bf07822e6216dcded055e0b6c16e8e7304ca0c4411e85db0e8d0b7616d8ded07860ef416e8911087e00ec01a8d75013234b407683011d8a0b4c76586710d5a5ef221fcded087e4f1a16ecded10ee14dc2ed85e3278e001417042db9bda0abc426887705b6174473942db86220b7400282da8ba3213429b85db0ba114de43b9395286a0a3404c800b060214dc17045d1909a21dc2f182e101ee36b42e8815f1a5917466f6964f055d173e1c083370dd116c61df83c12c4a0bdc75680f91b5915961df83c12c4a0bec68f8ead1d961af426a97d68a6f1b14765453188de11ac85044b7a23213b426b92f2881b08c404a8808846708ccb248ef308b63cca1a8c4ab178508ce6908d8e83d3135c64841e381f2138c36184bc83bb061c10f859f03a1062e2bf893082430e44a26409d91c62342041c30305fe05c2040c0830a920202042c1e30c4617442e781ed0ffa58640c54083810207741a581e30106027431193ff010a04820eec0811ba60274041862303d216d42dc80850b6e32749cb804729ba12e42d6409d83ba0272113c1150666079e0a09474813b02140f393ef013907a6a7e808083bb07742f6808504664f3c04e41dd81020d2c0f193ff010a020c090c7b50b7207743d885b7024207a4634822716cd0d2e2cf8dc6844f329464886df0b320e14b928ca32bfa104c19b8c1e83d30d2c04141218102020c112812083c71fdc2ce85ce831715b43df85ce82434ea42e881210f2e1bfa040c0850b7216d42db85b3194e327c52b8a590102103c0c584250842078c0c7812d2851078e2dc85b3010a020c11381e90b6e327c040840d0316108420e8b690282078c29086cd0e1e1bfc1d18c6b14ae296464a85b5194e1dac2b8856d28de12dc490879d08da31241bf8e8c83c716dc2d985b9010a327c0418227010210340c58421084a050452c8a570b621b4428b860703c61bfc713830102de07cca4541e38b6e16cc2dc8085193e020c040818b084210940a086690e8a32b4a2384a91611062e2db85b30b72021464f83510a821c3c04184bf0b7216cc0428c950b6e327c1a885410e1e089c2da8ca714b2295c040840d0ed6103c0f48b6901061b7c3da81e303ba1ec429881150a6e10e4026818f0df20d4c17d830319624f940c54537822a32545b48a5914ae1b7c022815f031e1d5c37c82fb06061ffc0c58cb08a6316dc2d985b9010a327c2da8ca706a21504387942b0986295c040840d044e2964303876b081e07a45b480830dbe1ed43d885310a6e0234016844b0ade15cc37c835319621d5c3ff8c6b1c820e14a4745378b6e16cc2dc8085193e15047004531831e0234a144351810216dc2d985b9010a327c2078a5914ae16d4653835103da063c298808d025a57621adc54328550d4611380850b7216d42d98ca714b2295c2db8c9f010210343b5835b0ae215b429b8013192a07a404185af0f2e0d44298856486b714dc2dc85b3010a325411381e916d2189c2cb88d906b63cc2313c083044e1b4437f80810b6e16cc2dc8085193e14340f485b5194e156c2b28439008641ba29bc5b90b66021411385b7193e02049cb86270a1a14dc21c4627810602142dc85b50b66329c2db8c9f14ae29641138081081a1dac9cb8c9503d215b42b885af0f2e0d44052809d813a22d476343518b7216cc04285b5194e5a3c35d853106a232b229bc227010a16e42da85b3194e296452b85b7193e0204206876b081e020c2d8841f011e2c2431386d10986145c37f8607005a112c2b784a90f2e1e74656853716921f6a313c08f0102107c2db85b30b72021464f8543192a089c2da8ca714b2295c206876b03d2020c2b8942b0d9a181c22584b7018a02720c7c18f1c0514560218822810316cc04285b90b6e327c04180810d9a5a12040c5b3010a16e40f482270b6e327c04185150a62050404086ff272e15962db85b30b72327c0a08b69009a011c025816f02e6088c1108c6b16125d3417f80b52ec635ca298c5b70b6616e469d45158b6602142dc85b7193e150c2d980850b72089c2db8c9f01061b7c3dc81dd0f6210bc6fe864b184205040408bc3195e1bfc19c8731074624fcaf68c6a83d316dc2d985b9010a327c0f485f7081a15920f4c1e90a6216e42d98085044e296452b85b7193e020c303834b8da21b34a1541e98b6602142dc85150a6216d4653834b0b4232c42b9822701061b7c3dd87b50f6217f437f929b18d607a421c864b0cd232b43448789123e) (ReplayFast.packedGroup 6 0x292a672c14119c934062c982110fc614a4729955d0b8d291e1f583ed189a291a67fd06f19fb0b3c0624cf787d60fb46264a3d87d60fb44bac4a912ea126cb518a3c993b0b1c64e4ce98b3a32fa673c32504c133961f583ef0a7e147a671d73104ea5d0266fca1715da29ea66dc3ed080933660f683dc8fdb336454a87ed153d33663f387e91521335e530849915350ea610e83a9289532761628c9c99ab267457689ac997f0fb41f78db49973129c24e8a58995f32bc2cc859314d532be4d5858b136532b605a875899570b8c1834c9d85923272654c59f18cd329e1f583ef194b05042a1851e993b31f451e8a4b094625d264dc3e907d6320616d842e98fb1aa41f583ed01c2125a639c3e907de31a2638d34509c24492634d33d25ee137c9a94c67830e563a631c5950afa2a32619c9ab18660fa41f6846698b312a45364c33985e07e46198a6b18b203044bd4c5998b212845284c5987d60fb424b869d18af12945364c4d8d3a123a619c0c1185e07e44bd83eb07da54d42488a6d09462942617c21902560742506ca0d15da298a612c75d1ca61f7c37388e12ccd30860c0812703a130761a6956a981b0864ad34c09a71a533a555c381155530061a4949297f70e04af04bf98aee16442c48b7297b3163c2c48bd0954f58845534bd3ad1a595255fc4a909362afa5c7cb7718ee3324b108cd083334da40cc4b59ad2e2e3c5ac838518c52e3e1bf8b8e978711b4b0f4bb5978a12845ef4b93824e2e061d5830a96fb46148ce84e121612db6276882c96cf38cc1c995be96cb1b442664b23814e02a43414b118fa21f0c3ab444981b61122567d7272d2a462c30591889573469c39391aa94f34f549aa4a5baaf628de51b90e309d643ca51bc4ed09de4ada4f2c3c301b202b410449c98a5e14a45ec49938ff230324c3d27109aa49ea49fd10109ce43ea497c92f224213ac896492f89da13dc9ac492d88ea40fa492c987093a296a19fc33f124a428a488c46d1221249619f846d20ed247e49686ee9223116c97348e3a1fa13bc98348d9893a31aa468cd530609231624e8bc2917b035c0688450916b2fe45674889a2ce1c948b5485988ae2162442cabd066e2ae2439cbb7066e2e7a42cc46f210d019e26b8066889311249cd482d8c3a5552415d37f0585208e0a0870f0a8a14823ffc28f05851eee09f94d08ee3507408d414b8e36052a2f3c55b2d8d1786111978a8ac30a5c3b8837a83330664a5f400f89ae003a25dc67d0ac2114a08cce33053e0dda059d7b50999003e07c83e70072016427f84bb0bce17841dc88b91076209c0078119016601e225dc0f90072016427f84bb119620ec4138119016a01e23dcc8af19ed1ed62ad84cc8f631c44bd547ad85c652e23bec37f29e11d660bd838303590d563ff83548e8309d4aca46e9988e073232bc62f0cad1b3e6a3892e87cb0f94733820103e61b3c74b82f705e205c2367c6cf1e520f9473396271e0a1ba40068f230f061d646df8dff0d86138c3a047599a3e1d1e2f794e28d9f0f9473386e9001a0efc1e086230da60bbc00a83f90d9e3c8a3a0c61b007a57c437743e59bfe1d041f28e971cae0d64374800d055e1f3c1df87c71e460a949b386170ce2311c31087a11e523c7cbcb86c50f0618bc51b875887cb0f9401d82a11b0d0f961e183bf1c663bac791866f07ca1d0416a86e9001a0abc1178617278e215c3a38f2906161b1441e862f0e563c7a3a3c6e9001a311c2348d868e833c8c15184751b0d1ba62368f228d9f116c77546cd8b7e5512363d54305dd19d636180f92c2918c615d93d68c4f0e4c6ec4615808a5f3a2f2c1f706ed176e3f2817d0b0e065a2e8c76d2cc1173e3ff979a8b630cec922456590c6221229bc7cb0fae1f0c6f593cc8a6315742634443a1be138493c443fae3a2ed21c3c387214e11b483d440587d241ba1d9c47308e241e21c5c0ff2f890e1e237847526110cfe237847526090cf63898306863311b429843158c2a183c30c9360816f00ec9e3882b016d0c4e23a846d20e50c4622e933685bf5d4484d845d265d0b762fa85ed0cd50b6e2fc85f10cd5093e2fd85f30cd509361d582a4833b08dcbc74199a7724dfa049cdfd28ca55fa02fc2e50651016eaa781cc801b0ef41e083b3055e34141178ded01263a2c14f82a307560eb47278d751d8a376c01d867129c2502c426885505564e5443b828d00b63b2c02f800d1ce60bf46d680f708860c641268247102e264c4e489e503320f2c3bd9672801b19c4a70884d272a0a3442893db10a6222442a882d10ee502c15482ab0c2e00ec132800c80bf016c7658ded01263a2c1518d751d8a53844268617053e393c338803b1bb60abc11783bf07823974b1282f70b623ab46d683e70d86138c68c805e801b19c41b083630d8a0c4416f800d001203ec318819d049e083c19e424f816e084c5a3405b81263a2c14f8e4f1d8a19c41518d751bb637b4a70884d272a0a3442893db10a6222443b82af28160aa4155861700760eb41178d0507660f041de82f906060bfc72e8dad1ce60d841b180f704ca0c4416f85e50d8e202402d819d03325e220cec1eb113e23ec0ce8c1d29de1a2a0cec7e50fbe0cfa049c3bf0786024c7278e3305423a9c76284691ae9024e6f682af077e0f0404983591cba589403b8ead0076067476582f505f6)))) (q (q (ReplayFast.packedGroup 6 0x279e38883372c69275e381870514191fb63f6898d07d60fb41f78a0b13ae279c5368a9115123b4c45d8a7c93cf12944f34a0b8936282a3f6ca4b13ae0b1c3f686910d2e27f23f6c7ed14be126454342d187d60fbc381870505a1297e24c83b7131a1f84b6b8a6a9417126454849d794b2129452e498d931a282c54a83eb13ae38ec24c8a5e931b298c4c64a7187da0fbc2b88d6d0ad1298e50584a71529282ea8089d7953e0fac1f689d72d46126c52f49d793ae2a7a4f0c34f07b9275e254898c93a70fb41f795e28a030fac1f787030a012746a478e40938b0e4c1718304932b0cecb10486999ee32e242dc8032f351f861f583ef0e061c1466f4395872a5632202c02700320fb416580c508091c461f583ef14162bb452945018e0a340a1e3c3eb07de1c0c3828cd486bf0b3464042d194ee2bb450941abad9e23ba041c5270e22020a044c2d11309020e29381ab078e35f41af808914d6216c54d8caf10d22a4469680830fc207b4280958f150d21a629389e1078d216e1af852703560f1c6be8a6b011226cc42d83e907de32fc54384b10b024bbc27586f92691020e29381ab078e35f41af8d2d14d602244d9885b07da0fbc65789d10fc20d4c2808a872b1e15a40fb8d0b010621a426992c68a030d7c29381ab078e35f469780891366216c1f583ef096259942809310878f06ac29394fd1a910d7e42d85290b862712044c1ab0a4e0fa41f78c6706be02241e38a7714c629ec2ba812b26ca43ec26b92ee878f04ac29381ab0112319c1f483ef078e14a49b28a87096243dc27492ee878f0f1c29389e0878f06ac293808918ae29aa1afc1ab0a4e0d7c538812b078e53f453543c794e206ac30185f107d20fbc2958a3d152a51b437f435f8356149c30185f107d20fbc5408a6314f651b4a808a850dfe34620d5cc9b0356216c4ca852706be275c54889d301620fa41f583ed13b60f1c4c28d3f1366083421880750946296463e849113f252ec06387b101d2285cbb7882e9a7f34b469785b707da0fbc0e581b91a7e0d5450b89750e121fbc109833507a6226c44b888311f2562c3ad82d51ab60ddc5438761145d275e1af81ab10b614a453681ab13ae216a1afc52707d20fac1af8c9b0356352642d89d3035629c442d4c9baa025c942938c9a9a8f0e142ed4d418596031269fc1c7038630724c3c98709d6134c94942e18d960b8269dc219039a34d60fb817094e314a42968a709503298c2978a809a431a342474995932a34824e9c9d3152927461be838513a134be1da83bb193a27e2696c6910d26296463e89f893af275c255852912f5275e29383c6932b0fa41f583ef13ae34b44ca84691a6a41c24ebc3eb07de34bc4eb8463212613fc8414d3589fe41b24cac3e907d60fb41f789949a5b11ec2308d2c9a5f0fa41f583ef25e613fc96e4d2d87d60fb41f7907d09fe4212690c5270e22216a4bec7c12751216e42d8a7b0a4e0fac1f6950114fa0f1c4be84a314a636f4a4f485b94c614bc42d8a809a3329f4344934098c34b2c26992b6938b31844e24c81870225d2630c52d14d5279e254898493c30fa41f5835e93af0fac1f683ef264e13fc98649d38a5629aa4e8c35512e927361a79412938b149c1f483eb14e229ac21784310cd2023c53684ab12f527063f986f90f41216e29383e907d6216c529849f085e19a453e4995a5c213fc96c486987d20fac1f792ad09fe4aa242dc3eb07da216cb51897c90b712ac67b8a7c8eff1dfcbc641ab8a4e1c420bec20f02fa06aa42cc75d0fca1e32388c3eb07de2faa2f2d59d1c8d12d60fe87da890b1c4419542e181fe0d641708869284d117e0c2837287930b344ba435dab660f241ae92e2847708ec1f684852a5a117c42c84b50bca071c22b932a8bcb0fb442c8c61004e0064bea44b588ae0fb41f7932109c2442a242c3ed232a115c11d43c988c2346211dc3e9190246146308027003208ec1e4884d090a4f1c01d96b320e603b409580c4890b0fa4242918487930fa48c283c9090b185c97d43c987d20fb49718485230a08b41f792ed07d64b6c1ef83c9297647ecbbe863324e6211c36186cb25fa0bd492543c9a72a0a9c47a923505424bec1aec46920e508ee1f483ed25c60fac96d823b18fa12044e6423b87d252ec8fd835d24e60f2495784b5246a1794426823b047a5acc30d830125f917961f483ed25c60fac96d860300564e5443c942704aa0d5c1ac830f05de492a25ac3e907d64b6ca5d91fb0c6601741f692e3090a08b41f792ed004e17fc150829d25f641cc6ab86171d1e00ec04b89d7096a2132242c66f25f50f261f483ef05fe0bf44a989d086bb0f1c169835d2a020eb41d5839313b6279c4ca859313950f1e0478c6086bb0fa41f582d3194e274c1ae835f8cd210ba1aec97507d24abc1e483c7066652ec8fd83ef25da0fb497183eb25b63acc01385ff13c2270419b85e504aa271414e885b246a22dc1af835d090a5872640c3e907d60b341cf83551901347e3f193e69a3311ec84345e585c60cac19487c90bc934569068267234d343e13a826f2271117e1f683ef08be13649904d0b8f921efc3a942558c660952684c3e907de52d497e8d07a24613849a14d058f921e82681ca1f15da2a12525c3eb07da5a8a523c3ed07de364a51ec5272ed925d651e8a4b148e54041f583ed12ea) (q (ReplayFast.packedGroup 6 0x2243448a6d19ee294447e869706bd022610f8021087a00ac4eb898d0fbe26ac04483ab07d20fb495a906f070203044ba897b059a3162044c9ab1952299c2c185b50ebe0edc22b951511c222544a288fb17f632744ba89f30d260b34536402b804210f44d5898d043e1f7c044808314d6163c015846d04c625d41d08c330b4a26cc538402b8112180c2f886ff087a087c4c687df0042062c535858f13560fa41f6802b0f060eac1e3c45b25550d7e16489f2805729ac4d583570106180c01580270bfe0fa41318c9d12ea0a741d08c330b4a29c43df8d31256a48ec1a1835905de493a131cbfb294252da0c5ca6b0b1e26ac1f4818b04c64c241f483ed0d120b4453681cb06be4ada131c3ed08ae098c344948914da072c1af92c284c70fb499d418b87d20fb44bc4021843e180c2f880890dfe0d5c4c6802b0042009c2ff83df07d217e41f583ed07de1b9c2ca85c905de062c1e38c9d053a098c1f9898d043e16542e4818b078e25d41ab802b0c060bbc37385f101121bfc20285ae878f14043f083c6880b0fa41f683a105a20fd60e3830a878f1f7c04185012cb2285c4a5833709890b4679d948925d611a483d418b931a022421e821f0b920f1c65486030be21bfc168818a87e74cd49a493032632496c92092150d9603fc1f983f50c6619dca3942d18b2a1b9c3ef875f07d20fac1f683ef0e061c141688a0f02fe261496f88bb0e21062e65483570056180c17785950dce1f7c3af808307d20fb40c58975100a5e6c1d083332cbe24f449a88cf12021e24837830b022a071c27d84612669062e2ca86e70fbe020cb2c894b126e597c19b8a1319ca062c50743c78b2a1f7c04183c7133a10144ba83370a3259622e4c21f0b2a263437386030be2022437f808307d20fbc2e4868d18ce5214639958f03ee05840b194c30fd91a364e585c907d60fbc576821f0b2a26343ef875f087a0edc4ed8ca9135a16dc49988f90d1a0fac1f6848f1302269c4db8697059226624edc5c907d60fbc576821f0b2a263437387df0112020c2d78a71136625d4280965914f6252c49b95b70676276a4e5c5c907de087c4c6843d07da0f1c6548d5b0fc214044ba89b38f7e0c6a4c2c45729f623844a2846d0f11172610f8595131a1b9c30185f101121bfc1f483ed0b9225e699a8967a60611849af45c987de087c4c686e70c0617c404486ff01060fa42d685a519b6072c0e38d0928ee17241c08975068634c2499c6e70fbe1d7c0418933128a56dcb2c878d066625d41be9412831716543af83e907da0fbc258818b25ea4ca44708461128a1e22434c54904751fb621e898d043e26cc4d5850112ea0b3416589b70956259a280c75f042e2aaa10fc08907d60fbc10f8aed150a16dc21e89bd10d226342808a75076e0fb441f8979151a3b4c4988a9b112a540455187e70fda23ec6908a6092f3022421e89bd195225e466b483f8ae6319c631421f887a02244de8a75130a2a6c6548c63011210f44de8985153632a4546898d076e29d44348a1f107e298410f85010106399447288d30a122a143f6963115451fb61db87e70fd920fe2da850101060fac1f683ef18fa33dc5018aa3107e1f9c47d88d50a1222ec54249858112263453a8985151a3b4c6538a84930b02244bc849914c125e6044843d137a0fb41f78d5b0f960fac247486987da0fbc3ad87611ab62a3241fc6970d26298467b8aa28ad315a40f686918f7e1752267c6030be21bfc0418a750a9231ca21ec089087a120e2cd859714e910f64c68cdb02f6065401380190162031416589750fd60dfc0cb4089931a020c0448ce9197e15cc21e8483099e0b3c1658975041e0dfc19d94710fc22a443289440899f10f40448cbf0ae60fbc71a8ce906ae020c16589ca8907022452381f907de38d467489b307d60fb424c8491134d10f60448a4703f233a41f583ed09220f2665c8985093225e2044c0890fee519c348857301120f243b085b5076e26341f583ed07de133c63e8c9d0fd620fc52e8ce5087a399453e92e9112a1c0c241930a907f0b24267c6910ae60224a7383c907d20fb443489fd133233dc4f78e6511d2211441f8975099e02c483748698d2215cc04494e707920edc4c683e907da27e44db83c719ee269c34b88fd0fd621a24fcc6910ae602241e487f7131a20fca80897506fe1fac0bf83b707d60fb44fc95cb2d46297434b88fd0e0614ec53e49f992ea324c4c4483fa9ce1012348c573079226341f583ed0fce20fc4eb89f90d1a1a442478a5093af26341f583ef13ad27e61db83eb07da23f44f3ca512d4612a44bd483f931a1f9c2b9808929ce0f243b085b5076e0fac1f683ef107e0f1c4c088fb11fa22544d38931117626b24c0c3eb07da1a34348848f134d20fe04494e707d20fb441f886992ea41bc01380191a8120fe04494e7004e0fa400c83ed107e0314837483f87d60fb4b51837f041e15cc1e4898d19b602c4267883f1082238444c8e6512625abc19b87108fdb1a4447e43c987922a241f583ed0fda5a8c24d8a548fdb12a44c043c98112539c01383e900320fb467f40898fda02241678a87130233dc2508a54811302243f683c90aee020ca5b88ed11c2399467b898d0106294476989e681131fb4044898d0fd633dc52c8a5f0d2e0b244fc408992ea21a40444a0b994e29ea284c4b10a11) (ReplayFast.packedGroup 6 0x161c11b8783054a20f40ec83ef059e1a24524483d87e60d5c3028239005208d411b912f2372472c30b8c47237e010418b84cd2385076611b82a507e608d40ec9141188e44d42aa8461226d155600c86050be618042fd802483b300643388237054a02c41f983570c0a08e42f98601046a17ec30b81d923b2311c8e886c9109a4e54a13802523a507661f9833d148608e411b837302f20dd43ad83570d9615544748845035204540ec83048d971b2c6c083169033281c1c2899a8fdb271c1c289908bb70cf400185db0fda091c40c45db847208dc1b981850fc20fcc5038a110bb6266a3f6c33d0fda206611c823706e606141f989c713aa26442edc78b0bb51fb619e83f3047208dc1ba875b06e6061411a81790be61fb44d089af0fca0cd41e6889f113222544808805098a1e3ca7d86df08c20c2ca7191e8900b15fc4d447ed87e61fb42cc858714c91fb611a91ef07e608e411b8373030a16b23f0c239046a08dc1ba83730f92584a3dec1ef07b91e8e4b484ab13b91e2e05882a48f1308e411a8c008efb08d411b91bd04ce451235ad6bd05490cf61aa833c8d1f0cd4a498a148d1b09ac89c433d84720d3c1d1833c8d0b0d14339c239046a524a301c7f50d7517e64d8837f1459117e4b9896f06fe25921ccd1e5254609a48b4419d8b0224c2001c00302fb0b24163817d033a2492125cce32e763d220ecc5f90615069e1c0978c833b126c254897682fb0384354819c813b0274498408381625dd2001c003059e25aca8084a713ed000e3018a01010627b422f8997070a083c1cc82390efa076444f884300060c2c08a81a713d60fcc4fa858702f9069e04189ed0b3652aa001ca01010627b422f8997041e1df40ec889d1206225c445889f1086226c49b8385073227ec3f7895b045608d41c989eb02f6391ca9b868d068a0d4c4df824f13d227fc32882d705b21c1439886e70dca19cc001868f0496390caf24003905220f441c886f0516000c04a811d034d19ce33986850d691a3604189ed041e076444f884304720c2408a868d29551df622f899714020e6411c8333060e0c241c989eb02f6045404189ed070a083c4f885990f79117e1cc8239075604ac1854399810627b43018a0108be0e141c08997073227aa22fc9fb0c06280436f808313da1fbc22f899707320eac4f586890ebe1e2c4a788a129fe08e4199873382560c1222fc60314021b7c04189ed0efa27d4399845e8efb020c4f689fb0c06280436f87ef07e627ac3af868d13a11cce4a788a11c81117e2c38858873308e411b839908bd180e1d6873313f6020c4f68239046e52643be860305491cce399877d81060b4a399c3b10e2308dc384c0c10549020e11c8235010630044f4408381060d3c4df89ff0e120ce416689fb049e19441cf92688e130d3c1be870913d608e418383a314020e0c4cb929b0e251c2611c8237071e0dcc0f683750f7e27821f9c19107e51a5e11c8237072e5262346c59913e1180e3f780b1058e265c4f5837f02f6065c2cb89f08bff28143be899a8bf30d4c38945f18d460b0a2e4c7c90f820e3c66c83768b8f2b2c561852d158d168e15194f88a33071c284c0a52a351406a4b881889f713cc270928e89a3239c01e960a899f52d44a98a3d1a0d13163f2948f079912c6062951b00865762241c4eb09aa4bba233c4e709ca134497a443d8b0216642c68cec880b0844107820d15f50fce11c82370ee60dea1f7c20f041a25ca1f6c69d07d71fec73f43e9894e25a21efc5930f1d0f262538972876f129c4c743a1ad7a5dd21afc5710ad61d9c2d742db892650da131cbcb16762ec4b108bd084770ff40e64083873e0d5200cc0830476153400c421f8e121422044c7f32dc500ae3e587a2804f0e14a3840218fc6171a00cc0892a0200ac00c82630c0617c437f808919ee00844c683e907da0fbc0138d570b4a335c1af86e712cd00660448cf700420fb41f7801905b6009c6ab85a70792030466d4027945e12645124019843e022401383e900320fb4a1883a129ce53a4062943921110e861f4821f0742115c22d9300874332fc0448cf70742126452a821f00560fb41f793230962329c52943a1811233dc65f802b150e29644e98a0a843f00ac2b985890afa087c65f8a8686bf0fa41f683ef25ca4c8c26f933485b70b6c66d85a30112009c00c8cfc85b7087c0138019011253a4a9a80c507da0fa4a17421f811215ccabb418b8e0a0cdc39940898112020c0c588691521062e044849914ba292c25389888113336c010808903160fa41f5821f004e006406282a10b46552c51784ab12e1062e015898d0c0617c41f483ed0dfe062c37386892676115c984418b811200841f583ed07de28e46ab85ad19b6072c24d8a61091e1f2c15095a4811300ac4c686030be20fa41f6818b0dfe119c13180890546008451c82db030a30ba16dc3ed0056098c1f48467004e00641f580c5099e5a8c66b42638906165441f89bc8317062c1f483ed08ce009c1f4801907d60a84aa580c5043f03b416d8432831732fc0158021145615f40c583e907da0fbc99192ef08c24d1a0c5c02b004232fc51583eb07de12c451483ad2a925542044c6e72d5100ae0448cf714a20b3c015408994da0fac1f6849b13cd00ae24e897a804326341db843d043e1f7c01089ab13ae00ac6548a670b06))) (q (ReplayFast.packedGroup 6 0xc3498711146103360668083046e0a94b5e82cb06cd033611c8235019a473c1568361010608dc3f882a523e602c4b5e82cf08e212940cb89b4835b53ac9f582b2819b020c06683b70006091c3f88237054a02c44c885912de10336001824705960b343d14083826228541568003047208dc0149499145a0a0c04181ad050a258c3bb823513b2091c8e7913323e60b6416b80cd1f2203b4b5e40cd8c2e000c123822b04ea00d49e3884d10a2202442393db019a016434a87070d16393443a8634835b000c11a903d048e2762098c2370f1204c452289b1035a260c1678a8f0fde1e2c11c82370052526451696f10b2e29a20d6c23701ca1ad2098c131094e06b40bd83f4835b08e411b802929320cc2098c789000604c406481ad12e60d9e1678366835b000c09880c9035a0fd61fa8964835b1fc411b8591035904c60988239046e00a4a4c84a70663176c4b741318f1208dc09886b5059e17cc11a85fb046e0a9407697130f6219aa098c9c70fe25d1c4c885b30052000c1dd8239046a08dca75889f054a07ac05881312de20cc42b99548855b0cf4156445f946212ac4b742ad855a29143f08367894a2922156c677047208dc014949900060d9c1bf89b113221fb43fa82cf08be032425089a50d3a39fc4dc85b1112e21c415682470ef91fb633b836706fe0fa44d8477d8d0a266a1b3c67700060a9c11a8237237a45143f689b113b205ec107877d04ca09a47d083cb112e222c3f0836705a62a3c3d980ed2dc211d482447ed846e451411c921d046a46f400182a70be617ec3f082d30fda1df413282691f42488491780ed085619ac9e69049245210b438f9231007648ac36284eb2be51fb625289dc8fc308dc388c2cf0d6919de11c8237005252645168239046e00a4a4c86771442000c15382d3047208dc01494991386000c4b780c9133e08443fa82a501621284511869d0e220ab41238a050fc2227c41980e904ce09ac1a291428fc308e411a92450b620ccc2428a328e23270c43888970b6239fc5194677847208dc01494990bb70b3c2aac4a514610f7e23592b4876f000c12389c683b308d422d845722f647cc0ec92b504d210ac96a41d98fc23f5204dc3df145900a6014809b03b2155419e8e310e220eda2abd19b08da46022aac557067a000c15389bb0e2215522ebd2ab08da4b022abc5d7046e1c241e48991046a596c4dc87130bb626a21e4c2cf0be617ec33b43b78aae000a155c8952a29076601482ab0792076454b8381145907661e4833d1c6208dc3f682cf054a0edc1c081d88fdb0cf400182a705a60cf43888e308e431a1450e43c9867a0f24718468f893e53e451d42ab81360cf415589a10793291419e8237054a03041e442ab81360aac4dd8a972eea03041db42ab81361f941d0889f113220cc48082ab0d1e5dd405887210182163c00189830192084c07484710fc308d4ab847219362162c4d4468f8b1e27621d0c239046a0f34a7583330d1e2762155c7e5013600a419e8003054e08d411b83a10f1a0a9405882ab13b228b44d880c105a6260c06482132f1a227c41980e900ea5c4c3348a932cb229a2155c237054a1f9410b947129d6227c44b883305565af41fac2cf07d312944da42ab8b6608dc15280b100060a9c06082d307ea0aac1f443f58dbe08e41fa42ab80060eec11a823723de45dc91682ab0552099c13488f901d24b44390866913150f7e0ec899e874308dc3af8a2d133e0a940ecc0c1094e25ba04dc029067a000c0ca8e3101360e840ec81e102f628844e18a2d1c82164c44f88971132210c438890107be1ecc15982470d0a28121efc7e5047208dc3c686df054a02c4b9581ae83b30cf401481951c62026c1d081d9113e253472089c7144229143af87e30b260f7c3c686df000608e42f9823506161a14503824729c611b48f441d990860cf401481951c62026c1d0823703b21f8452241d9908608dc0ec8a2d0fc31e2c76d41d983b2164c2cc8a688743026c19e8029032a38c4a8083a1138e270c2cd81d8874317cc11a85fb046e0e8415280ed2e2619deb2d866a8bb71b9cb5841d98fca05ec11b81ac81370cf401481951c6228d404d817b067a293c11b81d9152e1fc40d641d98136175c167817b067a293c11b81d88baf000c19e8557854e1556a8082d287e7540455041d995421fbc0d6c78b032d026e2cb8a7280530cf40018239046e0fcc1ba83730fc21d6c3df817903da06140148a4f13c6287454589bb066a083c123809b03b206b42ab41d991ca23a444188a12b9249141e996e715062a5c3f58aa10bae14f4552409b800600a44f187e1143a091c19e8a4f066a08e411b8373030a26ec0bc82a50162076404d43ef988e0c2a0ecc45b07dd06b62b9857b0baa2a5a04dc20f046a0f2c8f9889f108611940d64029847208dc1b981850fc20cf400185db0fda206412381d913420cd40148239046e0dcc0c283f30cee16b411c8235046e47548e2913b23c20fbc338809b0f061de490a8301218900a600183f3048e15541f983570c0a08e40148235046e481c89b91c123a6185c33886cb099a481233bc805135d0766001833d047208dc1b981850bb61fb43f08819048e07641f7c3f306ae08e42f98235046e44fc8eb91c90aaa481c33b809b284e1de49ca90c9109a538c36491fe83b30fcc19e83851486) (q (ReplayFast.packedGroup 6 0x5c6a1f9c01916910f2600c96c887770064b3b4365803235621b1c0192b990d1e00c95c085b30064a8942b380321a9a154c0192a410a6e00c8954850b0064a4a42838032503a124c019053508ae00c87a883cb00649f041478032051a0efc0192705068600c9384805b006401641338032181a08bc493293d03ee01e95f68107009407d82ff0492009407d83d506660a8c041837d047208d411b8347075a0bf4099914123b2411c90d8e4b2396432c01e94e101ee185c338884d10aa21449ca883927b6583c08b82d906c606840ef8a4d098a2a920efc00304561c140ef895f149e211c3ef86952cd1077e012837d00060eec3f583cd098a225cbc3868a8267092407d802507aa0d1c1c983ab075a0ccc151808306fa000c115823507920aa451f8a6f14e6289c4b089a90fd60f3438286e50dc21d7c44d889703be220c438888b01ee0c74a9b81e502660a0c14282b30d2a20a441c88172c5600e480f42a98792009407d83d504920d1c17e839307560eb4199808306fa13bc27a82a90e0a1b9c4dd8a4f146a52bc1079441152e19441f942a98be608d400b8a4d055258d444d8a931106572453f853f06c90f2601280fb05fa0a8c0418235219211d48054365a72e52ca1a3c35301f50aa6012837d29fe0f2c54e8213059e262a124c02501f60a8c041868505fa0bfc1548347047208d480f90392016092482342a9847208d489f91d72192486c124c0f711ce1b1422040fb804a020c11a80fb04920aa48f282a308ea40ea154c02506720cd41cf8a4c849319cc12440fb847208d424280fb04930aa412480250546020c00182cf0596286450383ab072617fc44b8871019e53e4504424980060a9c1b2824905a50d961cf8024868f00941d683ab143a266c1a382cf0d1228621a3c0b512d903ee01282a3010608d407d8347004a0a8c19a8365059e0b2c52497250d1e29121b2c025073e25ca1a3c2a9004a0a8c0418235068e407c822827104e63d2c821842b08da40fa1a3c0e708de020c11a8475227e3e748ff82730856485a154c0250546020c11a80fba07611d48f24083804a0e4c0018247010600941d68720810703ec0018247004a0b3c041839f04931a14a808a070676286c1f68586810703ec16680fb010619a41a981eb8a9a04e658883ea8107009407d82cf00060eac123802506fa1a14a808a07133628144b68a1b142a020c3f284050ebe05ec4ca8593112e104c3bf96f1111600e44ab8e4681f716c40018249048e0a9c01283ad07560e7c1c982d302720bf41a9824f0d0a023c5038a1d1336281450c857b0fca083c720817b0d260aa4141889f01f6225a09cc003054e00941cf82d30b62091c2f985fb027219ac1e483470a8104e600182a7004a0e7c2da82d281f71d7c012837d11160d94342895d00060eec11582351f363d1c1a98081143657940f5870301f604e21a3c239046a0d1c2424541a9f215022dac235011e3e6a2d8c2a30049161e50a896d094228222bdc235046e1556b858f8d1ee9150650a8a09093e286229bc26d229514c6334870f0a8239aa25ad1bb04d2489a241d03b04d2417a22fc1fb096911261088d1e834f1f940d343f589ce120a1f4c7d90a6d07660ec8f8e876f1b6429843a1869217821b3c6112fa1017e0a1805e867b1a8422440dd80320a9c00180dc8663161cb22431bae1a212216bc7e52cb10aae368888c83b309c48f141ad8b2e5da20bfc4ef2e8903360c096b88137037cb5d4083804a0df43f283a0805313b43b84025803200a404180cd29ce1fd40bf86050be618042fd8237054a4f2c012809b13b24d9c0ec85d6813700a406687f501064f2c16682cf013605fc0d687610aee129c4b9896929d6227c0ec82aa835b129c4bf40cd835a03320bfc17f035b08dc384808282ff0cc40bf80830052129c18d417f86620b5c04d8029019a1fd404181ad06ce281c9e58a430b6a05fc19e8a41094e291429f85d2867b000c123833d0192020c01483bb026e572444381eb042a539c5224367868a0b5c0d6833d0006026c11c823506ce091ca498a0686cf08e411a823723760d648e641ad835a0cf6199808304721cca0d6c1ad094e0cc20d6c0190662084c00180c9005203343fa80830c0a17cc30085fb046e1a1419e8247054a4f2c0588025035a0d840748075093a295c10c812b0d3a4e6ca1b848f03fe10840b74361842620bc4188871113a21743d783d2867b020c01494e714290cc600c809b005203343fa8083000618142f986010bf64f2c01289690662091c342896c866308e411a833106b2475c22d91d2866308d411b91c108b6472218dd4e713b1026e0418195047208dc0149499054a539c04d42d7859a03360148083019a1fe418d42ad87460b4a0d6d567005104c60b1830a810700a4ab38082819b000c15382d281070cf43f08083149212945224083847208dc0149499010617e43f080cd06fe1552066c239046e00a4a4c80830bf21f841f44083847208dc01494990262020c0668a05133606b450387f1055a1fd415280b12de215cc2bd87a50ece2842156c4a5143106b616582cd12da12ac50c40cd810608e411b80292932033415681ad14420b2c166845e835b08e411b80292932000c0d68247138506b611c8237005252642aa8239046e00a4a4c8003059e25bc06481ac855b08e411b80292932) (ReplayFast.packedGroup 6 0x11143b78dc3092d23961a296c48b930b8c1c785c891ab1c1c3e9804905b20312467c2b31187037416148bb80da01a410148b783f24fb49bc86a1092922b6306938691471874a58488da926222eabf84ca8e1f1864a6945458e1e15143a94887910e222c88d84f121ed222e26c84db2201221eb74912690ff02ac101487d88a2113c33e856c8c7f185c11e407980f218fa367c0790d9d17e603c85f88d5701e4355484780f2279241bc07917a502ce03c80b2902f01e4606480580f235ba363c0790d8d1f6e03c96ea8faf01e4bd9454180f215023e9c0792d191f3603c97b48f8b01e4bd647a980f25eea3c4c07927811d5e03c8dea8e9f01e4a0f473d80f2550a343c0792b4d042e03c810a8bd301e4a3d45c180f22422141c079050516fe03c94568b7b01e44ac422b80f208aa2ddc0790e79141603c93b088b301e448a420980f24e92080c0790201081e03c87da840701e410441fd902e2f3a0fac7df2cad022e0bd875f0115025e297963480f301e4236846f1b36115cb248efe80f3080c0fa807908561f1404b87d303fa1d3c3eb86bb0a0a16ec2e082070d623d1439282338e425d3a103c20303ea01e421587c5012e1f4c0fe874f0fae1aec282841f0b761704afd87251dce3d1422d8f032c92574caac84ff1e35080e0fa81fd1e4e116c777964908ea362a0fec42900f102de0cf80b683eb07d443f8eaa83eb592476484751af1047e3198846812f01e410185bb0b7e07d42e093df03fa3ac404b8d792c923aac22c811f084a3a94103852709fe05c42408c91193e08cc2978ca2840f047c0fe82071d71047e0fe807908b239dc282811f04da16f475c84231d4a025c6bc8ec92c923aac3eb87c50b821aec24086b1178916f63e287d30a4e1d5c3c44459a7be07f4758807902d6057c6f88eb91b6203e42f4803d2c5620dc429845903fa01e40b58eb902be36c42f48df127be3ac407c962b106a230c2128ea517660bd473044598a0a047c1348240812f4f7c0fe8eb100f2080c3e980971d721a1c6d89643084a3a9417d815f100a0cb443e94c5116e1ebc714423388b208cc2dd85bd0df258ea343c1fd1d9207f404b8eb90bd24f7c75880f917e237c204bc1fd012e081cb2180390d0d025e04b80950f511a1e9ef81fd1d6203e403c84231d4a081c08f805d02d639dc282822f07ce202442683671be1081e216807883fb11646d9823280f316f42dd84590466169c03c833304065b1203cc7d7040e1f140fa85c10f9a1a1c03c8d171aca07f46f88427083656e42828df31bf2384407886bb125507f6343807908de359203cc1fd08de1a1c03c87cd03fa058c6af8da12a5907f63e6807903fa50fc21381631b6107f6343811508b208cc2dd81f503fa16f42d285a707620732343c8872c92116411986871d5611b477f488788b208cc343845710ff116c7644869909e4e2c73147cd80f2116411987cd04061f142dd81f50b7a05bc09582fd06021e842d44815886218ec335471f856a0a92386c5ef0cd501e610181f528d201e2385c0e70e8101e66f28d25040e080c0fa81fd0fa636ac434870d0e3e1c2c73b861d00f23a2440a861f05f60cb4b278e1f291a21d61649442902b141408f87ed902a5942385c4590466109c34396431ae101e622c8233276a39ec36180350b7616f426f8e150e1620fc456877710fe209c2d48059038e1fb403c471f9b564ed473d80350e3e21d43a184271d1239dc361944490eb00d42828d3704ea385a437c619169d21a610181f50a4e05d242cc33b16b52116a8382c9291920fe01a95c327ea206240ac815103120f6bdf890e9053019409a4819806a015c133807c8f1316ec2df87890a02205e4e48be0900b39dc10187d3065a3984a62963907151fb60738d708fc318ec20c47bd89fe1ebc70c96028d970d6436547b19b2a11523d7c4ff118d1ea67558ec31ca11e8e14f82c28f170cec61547338e6632523c4c5bb0b7e14045e7477f96ea2dc42968b788a172354285477d8a5a334a3b8cb130b162c9a22cc77108b11c4602c871088b311c422c8efe8ee316f42e093ef2b721dc4764847d1af11dc623b84791b351dae13982712b591a963e887c30d4a1a8437a87528ec30e0445145c986861724b3f832d0f7e1ef2355c0ab02ca1aaa399c4a109463322390c5c317211bd637d86f502651c4627f80f90a66235c45788c31c391c2e30e804109be247a384c2ef05f23c5a383c08312d200941d583ad073e0e4c4c889e3138e270c720889f10861b96106859b19591b860ef816e8d9f01bc6d446b58cce198409946a783221dcc1c9966c8d2b06443b995d109960dda347c54d2f45073e2e981ce8d17061c10c81d08cef0864a3581cc8ce7037c0164663868a55aa32ec3af030e1684617465b894e129456182cf17ad19661cb829716aa04ca31fc37b04120b04a6d4635818602ec0d046158946535a303c61b04e61b3c77c411d8002002408e4605859238ca201cd67080517ee2fd863d0c7601cc01646018ece1e822ecc65b0bb219622ffc03300f917e631f9792813b027410f401980322d9a2f0c01918c9176e00c86148a2b006428a45d780321daa289c0190a25063e00c818e80b7006402d45d38032553a2dac0192f31161e00c865c8af70064385454180325e42262c0192a49124e00c8662890b0064b8244418032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fa59bc1891cf916062c08c24964f043cbe14347acd60d1a1f9c02507e52c4e2ca8b8c95db56bc5428b74953b4f2412c965c86270c4c97d846f21352786236845725110bb60c482ec89cb13944f049958d02245400c493f953a265449f4aab843252044aa4a9da5ee4bf427a90f8952b2a7454a49eb859e1c1c4f5478b8f16305419c8c788d57029c3554aa5868a4d8a4f0c4eb13c12a8e97d847125ed2a865e58bd108922cea196c345060d051e196966b028d2a7e01282d9130926de26e89b725e92a76235847124f12a6e00d93d688271f7c2094a8ba8a215c2262d66b0989286650c8a8b08e6414a54bcbcf173a2ec2176c02505da0de254ad29f08da49d2549c10d04051fee01283628ea31fec3a84a9196c60ce45a34a8f824a05c2544c1412b261f543eb4a8795122a1a546cba517320cdc5d64a8b943249d2544d6ad070a0dfc5d74a8796862cdc59c4a858b2e166c666437385d20dca541cccd189e0e0463a4a818f4e18042d34a7f813227d2176c29705da0dda53ec5fd0cfe27e410349eb850a27aa2c3c58728fd118e2318f5708c23d7a231c47b08c63fb253dc0ab053929e65fb8247183526d6a4289b52952221a53bcd4f1d9e3d0253ac10b01651b36366820694e71eec11088bb01aa4f5a538c7f50f4929be34f8640889f02b4227445988b20bba536c8bb27ad29ae368830a94d319940994a6788b63f6a532d4650865298e0958e0094c31da4a3f4a5f8ece081a52ec7cb0f492966bc087a494af5d5c6878d1484d7295c138826b2265295e7bd82651f21295652a8a5722f209c47e94a5784e609dc7bd4a55a4d2456c13a8fb6947728ec8ad913304da45e251dca3b04e609948f843cd8fd60f32289c7c90a25294e09681250059293e1578a4f04d609946894a519f2609947be4a4f855e348c1338de2949b4fe47dc4a4ba2c64a5c13a8fbe949317ac9cb4a47aa724f1a522c27104ca3e5a521c24504ba16fe15785be948301bc0b74a3f8bae1d3a51ed3d7003624aa51dd1db04d249a251cc18f0ad528d6ae28b3a86df0dbc08682ee922b063c48a4a33861656ac1774a319f824a7413a9164945f0b8c4df4a2d8b1a162c5a14a2bae8e2e6c5de8de1177528a62cb8b3c944f2edc5f08ba9167a28963f596f0944710cc2fc968694431f1437f47d78fae5edc09949b1936231e250fd1dd22ba09a493b4a1d84da09cc89a4a1b84ca486250cc46b08de4172241c4832045050e1728142942f1fd435d87cb2e5d28565a08b35066e2ce2509c7c70fb21aea2bac575170d01be0378141083128463e08dca941f116c8454a0da1b23dfa505c5eb0bee1bfa22ac0ad031e115233ac0330ce92826b9191fe940f09c4b834a0583be00b40808170940740cc22e919a9403415cb7649ff846e053c080804d040601cc055802c93fb469c13b8f8293f72e8c5de833717d127e631c871c93ef08843a9949a93eb1f1439e830a93e71b6c18349f18e2a54724f7c1ff03e2240c216817093db4e9c0b749eb8d0604ca0b6c1f3040205b24f4cba90ebe2f8a4f3c63d117625ca39bc7e70e6d27963f487df19e1186630c861d2df646da4f1d3ef0d0527864ca91268ea704b41dd47178fa21f0c3a94459877e081c22c871693b71f5410085228a271a0c28949d98f921a0c38a49d78ee6531a4eac6490265274e3e694488a034264393909c83fb14040fe49d19176096a4e5c715040d01e61718078939301a413049c78a8612e2014c03f0051270e3f987a8938304f403949bf868a54724dec5bf04c126ee11188fc937326e48c384f5231926e627984f7236126de2798886936b221c27b94849367044c01647178eda04ca366c6cd0e2e04ca410c4f721391dc6410807c8af31dc42ba8579163526c65bc8ccb2c42334a4d7cb03093e2c524d6d0970e5a427a4d5d5bb14f126a627084f72129269e0859448934b404480e84df2029268682d872520bd267eb52910e933b404480d84612025266e4cd84f309ea49ea4cdd27509ee4a824ccc4f121b9265e27b84f525ed265627684ef09d24c0a38ac7190e2a04ca4c8c1df0405263e0c7856e931712944c5498d8cfa081a4c5c4a71615252e49792fa8bb7176c4a5498983e207fc474816c930326044c492d70e524b324c4c7270e5a4b3a4c2c2190399260e0a8815d0405260693692690e4a49924bfd3a320dd02264e087c9011125ee01287f509261e824bcc64519cd25de1af85a692eb1fcc3d0497384c2174c0a3820292e307e44b7c1f103a125b60e181b9040525ae2a6871c904f209c2ff496985d200b2176c2ed0265259e9bf843292cb0bac183496382ca054c3e9496182ca054c101416782aa059c101495f8ba6080a4aec105005903be07780eb0405141e29489492aca141a4adc95b2066182c818495b8c22185c851495983f207fc089492b8bae24aa4abc3bf05d21f4c016495583be4f724a9d3b32bbd25360c7856c9297589418449458c2e186c8964935aba238ca0d0c1a10a3d24ce3ea87c70ea524c605680a90f11243e382890e925719f422a492584262ac248fc5d70add0dc61b8829c831b06340c4802c91ab01240a681590fa6235406281b30bd1245605684528287050c089490f848e0ce49d7490986c603c2481c1f12a5523f61e0813f040523e678b96c691d3049409680dc81ab088406a8202892f) (ReplayFast.packedGroup 6 0x1adc51282a5075a293e1d58d02944b05b4a3582cf0e0e0a7c302867713ea0c3418281331442132c33f96cb0f49110e0838421059e110c0ae812b02a2546c52787d28887041c21086b7059e240c24a844314a22312221c6b7020e150c332865f059a1ae4221487f814e21fa3c2c989058519d659d8bcf174e28945d8463f8e4e183433a4443859e341c54a89e10546041c29380b10e0e1ab4b118a7f0dbe1bfc0998cfb0eee19b469b8785088618fc3f1c46d22b91e165e78ac117625b4c5e441abab624a9c3c2929e80431f8c0d580208faf2b3455e838115750db61b687d693e727cc6894d5188f63f826a6cf6b09ee3fea410c821202d1d865638abd159a1d8455d4aa7838e546a4cdcabd158e2a9c5664999933643544cc90e09a931a74be94d418152114a551caa308d611b49a84c41859e1c1c3fa8c409a7f2ec4b1a8bca949f0b3c1028a4f28aa2312528d75908da4fe4528444388864a4269bd75908da29324b4d6a112d20dd2698d6a106ea0ba41bc802d03ee34be0fc80729a5b49dc7dc827522b934961649464820f041c21c4d238fa60312690c2cf0e0e079477d4d1f8152038a083c79f020d261e4c3928c81674e5c00a80b28c7f185ca9c863e9a3b1f142604c91a6f6324458e852b1655346696792af09be4b1268bcd0f01893456931847724d52d6e3158b570a5e2d6a689c3071a3a0c32687c0a505321a0a684c0710989341e683977b038e2a52683c9e10a125dea083c6b70d720b3c332865f02e633fc08386050a12538c289c5131a0716bc18c4a3f85ee0a92289c3ad0549041e0b9866529c6199432f81070d6e339c9cd8cff059e10c43f08b4520dd041e67481730d6e1ae416482cf0e0e04b40928107147e4e5ca15906f0542144a67fc12b02e52a262508a890a5e14a46514c918a5e14a4590410799ce05cc64781069513568c250852d1921041e0a08a892b262fac0398513020e0a6401648c5ad1623145634605a8de18146d28e370e7a275a5b1d53926e127864f0926f24f12d6e5ad8b6299fb4a1c392928a8faf19fc3ba451b8a36269a25fc1410d9a1f5c3e884bf21191216111848499ef05046fe97b704c133be3ce85ae99d307cc100817499cf07c4a524885910a2b2a672c40f00e5337e66f8f4e99c709947c94cdfa0be09d48114cdbaa3e084266cc49501be541a65cccb921aa13bc93d4cd78d62176266ac75702651a3634691de94971884a464a458d5233524feca4b13fa09cc5224cd581c20b0a669d57f03fe4fcc38c832e947f1adc35c82cf0e0e02cc28b8a3e997f067c08d4cb989d613b48704cb58d6a19ec33f85049117222cb124caf83f20b0a656c10905dd1bc6a3284308dd7099c8ed45dd8de2177437549a19342418a522c2711fed1a36522868c99535cfc8b545658aca0c72647c09304b6519412e81492f6d1a363468f8298f70d942474c4fa066067c85b4c45a03e067c8544c3f950e2d64654865116c5300e5ba8c7506fe313a2c5d6e707a659bc6774575887a162c2ba4b6396c631141c18c8e96a74e8c15244e589ca24fa315c62b16a630fc63d49d793ae0a7c6014ca9950e2d643288b5a87671374956431986320eca653c4a92da918ae3158b52993b25fc15248d991b2129c24c8af491b3236457d4c9b965a0e0457743b387664c0423a907499271aeca1b968e99075c64b884c818c2209a463ec62f2c8131e624d84a9160531ce26a84ef215d319e134823c98cb31949a584d72255319626a84ef222d318e26a84ef2181275615982c305261c544ea4c4187921aea4dac9b518822cb42518cb09883127c2558b0e971f1f2c16149b193622e3c3288262835b06b45ba492b831e113a2ddc92b0b75027660c8c8318fe02746204c59a33a42c427191aa98af11749994c338c364d82615c3852d55309613491fe98371ac48c4486b868221ac7174c15a31a461426a9182981b13ac26a92ac98032b042538bca97f742ac276916c97ef19446294b6396b62d8a5f8cb79278d2fa616186a92d4d265e6d29368838b07dc4cb41bb838a06ec1014a93894a2d5a4ecc18f0ae107062eb856c836f07040db820283330664a3249b78fa227624dacb3119e2128465a410982122a4a443c9b5110e13d44db499f88f641024cec99d133e11a423d90f48f6b38142fe87b497a7263422946798cf219f42dd82dc97a31da42d44bc5899615b252fc7f914bd263633c898c8993156c26446558caa129c2528ac8937b18446bd47a98f5226f2572c491091e567c0f881ff15c92ed623a845b21111f5ea7987d696f301045bc4bb393b61b324e5c3c113952ebe2d081d4975b0dac70382ee974b1c64a854ba39c662e76acf93a297234be488f84f726ad2de601d803d20212dc66d28c031c651c362fb870c96d713649a14b6787022ea25aecbb117a20e1459d4b5396a62dec1c08b5c969f2bdcb1a8b14969307cc0e64b478956128c624461596d62acc2508b8886a3540c5da95030c2a0d425a0c365092919263e487cb0c912a16b5b803920592796a9692f8932f07bc0e6467589c619d202dc02500b5150610c854091cb164454247e789de265a0c5c7eb03151c2636987088bc305f42f046a18fce2792108c2112829125e350849681ab0f0c06a46db827e239208bc53b022d0dbe36d836e9673156c2f68453004617bc26645bf848a)) (q (ReplayFast.packedGroup 6 0x2d5c2538aa88cef19dc7fe82731f09346e4d485a892b30b0c4ac88c28a8f151cae74d158592331a204c409168133b60548b40998f10cca32844296ff14bc2958b7e98cf09043088e2a986f326458c84a3199d15de2bb858f198d15f62c4857d0b2a33b2388c4d70e21139629384e4976b2d146d445858b2216125d6c61118cd2e360558bac953b11c45da4a5f81be55d2160c0690581264e1de8a5e87230e444c9495d847225724eec707059e27724ffc15f13fd01e61e0807893cf08d44f34973846a25ca545c5d71515100e1f18402803308dc00c4a7d8cf629f251ec2351479255e11c89568d2f13b4a4146598d2e19624d7ca9d2afd26ae61b97488aeb0ccc4d545038a0615d45c647339a361ccc4d74c11881636b256ccc11168e2b6230ac6151a2a12ac30a8d891a29233e3a08fd085d70bac467473389561cca6e2cf9b06a1370e9b9927a9b8313acb5f4997932e29126dfc4a72d9936f65488c8304ea3da20a5d6c7098e13340a582bb021536ee043805a8a830534043854105a508ae12282af045536de0468db3810e00b2683c7c11a0d36c678b8d1294cb29947cd4815902a10e26d7d15b2a5a498a69bc2152ca52dae5b5941a99fb33f49424af381ba0b4a56dc33b06722b6a2c2c59b0b092aa6a198aa915e60dfc55b4cb39a6e45ba650c4e322e531ce63991a509ae42e221ec43d16e92cbead29674813b027463a4b1fab3e262a586c1f9122a1242585d36928ca2c2a24dc49b09521274659449b965e126c5864b05960a12a424e8ca0960b2c7c24d8b049aaf135c27792ca958b08942a4816e95772b1c5628ed3157533c68619211120a48222bfd11d26a6138c99e42c18582096a2bcc5790afd19263248132862b355c18a918d0c1a462228ec6d90a392cc667884a5094e2cc26d6c6730929127e24f8afc9b5719cc28a84909b531c1c749851487af0f5c4034cb799ea128c65b4c9798f22c5c24e8c968b0b16146764ae59c662b9224fc49f15f5312e62591fb182a4bf47ef861b1dbd312e6258da92f8e361a6d4cffb09be3fba625d21109be48224b7c495116e25ba53fca7f00592c9625584a1189528b65168a348aff2c54596857f1649368e26384ce98c35a741544c0d981a318201bc037007e3d826d0cd6d153e16ba6cfc0bb018600b25fcc0bb0186086416c86e0835b2fe40d64b85a89e4ac20d6cb8503592c2e248848f01be5c824c5c98b1615366e0fc81f103991b36a1587d50d992d0e05a8b429b33401413392189b2b09d41348f9e9b2745e48ba872522f92bd61348f62893f127c2558af498d7128c6354ca7848e2b4a585cca71612126c5854a9395262d62678cb2d095233c2519c0cd146519ce06d86729b1f47a41338fc89b1b0bd4a4c402b8f8600aa6c5c19f2169362624f8aac9af316bc6b68d789b075c0c26984eb1b05361e8ce84df2355360e9058267234936060df81b5040535f67c982691fc535ee57b8aaf06fe2ba26bbcd770b5935e60b189849aef3c5c3154d7584ce3e8a62fcc5f190e0dfc5c54d73861623e42674d678e4a5c7a6abc3150c3618449834bcf979e355c6b34d7191860b4a6b7c7cd28a135a67f88faf1fa23e9c1708fe88b2f493491b92ef05c24b92233c5970b2a2d0a1fac46707e9359ebd8918c970f16542cb857d170d2f3e8d8919f230d2dae7fa8fdd09b63f9a233c46716d613c45e74b6b88ce2dac97e4d6585860b4a51aca35179506b65fc81ac8d9b050429087c10d992dd663a8b75070a33325b3cbe316ce2eda634c4a52e1d0fd663483f52606134c9a44b858afa165c5c24d6396ae5c4a21ecb571e2e10f45c6cb8d0afe2e126afcbcb094a2f32467c2e9119d35768c68fe704ce4802366c7c90fa21b326accf8b236a09bc8a04d5789e213648d24b8f81ba2e3a69bd2bb04d247aa68ac6151562128c5b44d078f921f443ea86cc9983567c9bf8a44979f136c97648f991f258923beccc10efa3332535d6c714d613325e4d4c526fe10ba578cf4904ee40c255acaf106fe2ad25a6c2e3145e1f241ba467d8cfa4f3a54bc2d928a52696a0c8fe508fa3d4a33bc27104ee46b2221c443134a1f4434745138a2619da4d2c9a51a52110a548d74b294e445c26f90fc942b0e3c1aa49a98bae15c24d2c66908870b3c3838a51088523be4d289a92ea641ea1e3c46d078d1e2e4778a1488931e2c54b4443888631042244a598b322cf2477ca9106760cd45a64449aa02112468148418e521cb48524449888629642218f9b1a0e0a8c5e782cf054204541668443020e149c5e480b1142211249b1817913f62854442820d152e16640d4884111de0844abb97489a0f0a8c5e782cf0886041c0a8815d059a2f2468383bf0fa6546a5e7c443179e29663fa8bc905462962683cf9b150e34549334bcf9a0e110c7cd946b059a02c415082a30893041c29384432f0228441bc9363150e2a344fd8a1502f611245e74d07952a2f262218bc9059e546c04f80a1020e284c4c14bcfaa025d225e4c2a308862f3c1678bc8979f0294a8085af0fea324a5e4ce9328d605cca8085430b5e169c3fa86010ece31542b84a5194a20eac3024a7f83be01ca528c12b0a25289638a9362888754042214605825619da289c0c30176077ca2944438886289409585130886199432f86b90d6e18148374a25820e150c332865f0d72) (q (ReplayFast.packedGroup 6 0x58d45c481a9841e06a4aab83d281a703541f482cb004a150c2a4808f0442034c06880b9017e110427080d702021d4c0288c110816273c18d869507bd16ce5b58271179d0f7e16780e5152a2a4c1ef92d31fa2281c8bb44e181aa034404782cb0a9a152416782c709c2299416e93cf0b65034e1f480250a92088406880b9017e169c0ef80d31b4e158c52f818e81a703541f4802501a202fc04780b90882077c2a485a70596153411082cf09c21d4c06982030ac616cea6489e10b470cec11944e18a92119e167887a81a30fa4110808f01e2034c06a96df01a200944fb44638ed630221fec4631be10fa62d1808f07d231a4151842701aa15240478221059e03c448194e30bd629cc7cd887a87d3168c15180d50a8615342a4808f04420b3c63480f101a2034c48183190b4e16bc3cd879514461c3416e94511c31035606a83e90836055c0b1808f07fa02fc9cb85eb0c4603bc0fc82c7004a08841a2830b04ba042463043fd87d2035421381630a8615240478221059e0b1c1fe93fb068a27445a9847d0c464e5c00a8c5508cd11f618584cb08cf0d7c2d384e081ab0b2c23e854307d2023c63481570442369c70f80d5084e15342a482cf08cd11f60478157044231a406a847c88cf16cc1998527068a0e4c1d684671ac63e62233cd2f08cd13860d68e1088fb0d144e8446784c616dcb1a8a2a87d3119c21082cf0a9a0b74711802502ae058c047822108fa22f407893c3100a02fc9e7818f058e125404d83e92e6a510a23ec46702ae1d9c07782c71c52023c15082210a860b3c2a684670e1a07e44d380bf08421524711847d004a055c072969d031e0aa40d68109257a35a42cb8deb0c3a5ccc236920288cf0b2c04784330a9215342a18e2308fa00940b183330a4e0884167893903f20ff405c80bf058e519423389b10cfa102c0c782a90fb606b40c48f99150e138233ec807004a24ac33e93cf2d1e104410385fd068a1c724d8c08f12720b1c219946507fa0a8405f80b103f215242a685431c4611f401282cf02c60ccc29382210f4e0aac4d8840b031e363451349b1859e023c163843328ca15244d88d639a5e11c47864d2f8c32357a4d8c2cf1c21119e0478939058e10cca3283fd0a9215342a18e2308fa009416783330a4e34bc4d88467257a3e64543887b0312102c1544467835a119cad786951ac526c64d88aed12224d6a697c08f12720b1c219946503f215242a18e2308fa0b3c11087a7055636d40d68f9910f6273c9cd493982ae03bc3b3c31908fb388c01281570a92023c2d385af0ece24e405f847d0ac6157c0c782c714be389c2108d2f1c530d14a214e27858e1524047843328ca0b3c43d8a2994523c3223ec47d127315242d385af0ece055c11089391c460b3c2a1854d011e0b1c1fe80f11c4e0b7445e857109965134aa34e27811e088407880d327f65a1c2fa88bd20dd388e0ab8221011e31a410180eb1c3e0c621ebc79b07ad387e2a483ad0b5d31a615183fc846708ccafd4b37801a0abc0728df50c3a3b7c2368d4e95430ba459b467fa1ae4a0c271927c88bf2d74550437184e609c47f140ab8156117c33f8370945324445e1845b08da09d47ed4a27835a3e645138c6909c11a8626583088c33162451441778c3205da1d9c4f307651a4e11a8071005916de5ca8b9f17522f845f18bdf167a1a4c38286a10dce16da467d2b925a2233c8bb44e1a1da4b1c95884e11a7d0f7e23883de9c3b3c5c1c885a89c3311441af4a31a4ea13ec86e46778cee28c270bc7672c09112e22585a69a2304241b586c69a0f341c292472197121c842968d1097135a7c5c447b1a2ea5a6c7e7447d82ae03ba23cc26523f9113e2b1844e88ef11e483b90a308ee427a23cc47d260a11e49ad447d88fa11ec97f4567821e02b42b387b0936f26dc4df4e079c0e5dda2d8c5b10551385640b82f103a20604baf4e139c2646cc30991b49c271844306860b236d38467cc887a8d9719c43654e0f9832091c5fa4c33a6e25bfc6194e098f9e1e82324d33f26ae447c48291a68ac300941bb85610c91381e8d6826524252b3656486891599044e0ff81130ce534be2b88d2f13b11bc6a8786f0948329042184e0389265e026ffc6b91319329e5708ca7158d2b5e5718dff15ad38062368f5e9bff091c5654a6794ce3f92437d1b722ae21bc85b4557aa5a115c2ab4dfba476025483c4df988c228326fbd12908f640626f9d0c908f6402a6f8cfe51fb611a47a94def9b365152635c40718f526e64dc90ac893f127ca2c84ab18d537b637396d298fb0c5463e4cc3999a160c661487d90fa15aa6f5c457232d37a604f80e29bcb427c7ad8275205d31f66418a9118fa51e26f1c12b0b5d2ece008801d1821296626e92708b7326d437387328b6f1664b34451d9a0e14745d945b38b6616dc2dc8c9e945b28b452c8be29bbf00b455bc0870dc1163e558858f156d317620d849085db008c176829c968f2d1c62e49b389a642ba4d4c5d31365161650596191351140e2c285029bbb084ca7680e8992b056c024814f0256348a581cb03162a127464a4b038932129c5814ddba8522612115c1230455373e0b18d7903a91f863f084309b9b3d9487782752155372e2f082c29b934b3c96284e321d510f6ad7843c9b8f07c40ff88e902e136a69cb808d02e52346468830c9b13) (ReplayFast.packedGroup 6 0x2346dd41858762049c2f681c51b360a942f58143009e26140c2802503da174c53d82b5013601cc2108a40824f0f24093815f012e049c1e4808f076200941d48540824f025c1d8808f1d0e0a941ef866b0c760f240a1859707520b4c15b82910b46598c33582dd004a0a0c097812703a617ea2d1c3b107520b4c15282b71d0e1e9c6c081510861165e0a181630861154e9be839105a50f7e04b808f1d0e0ec401283df07620a9401286f319690f4e01283de87930ec40e28d9b175e050c04b802507a619aca4683c90c76013c03985d313090f4e1d8809703aa07ec1b0835306190f2621282dd0e1a2d04226906e83f707ec5a443618f2e1e4437c87570cd50a0e3cb87910f8a33520a1c621037e0ec40a182a4837f030c9cb4143884e10ac1d882a10e56376a04bc3b1004a124ca3f81bf012e311c213842b1bb5025e0df83b1004a124c332865f06c217f404b8143060a110c6998283064e21d20a1c0970cd20ec401284930cbe19941b086990bfa06fc3fa85a3068a050c1034097812e0b241e44361876200943b18132812f06fc1d88025092651fc04b8c47083a37ba04bd4e707621fd41669591004a124ca3f87a50ae606fc16480970d3a19a42d1874f0f8a1b6c0a1c9c713f1025eab1869d0dbe197c33482cf0c96009403a842d084a515462680c703f207c41028d9b08761454a66874f0f8a02c438081430cc627bc5f58333095e025c1b086191c1e29e43f48731127a22541e9824717da1ce45f943d398161ce460b436186c2084c2cb882f1062238444e924507a61eac3f5855319d50d866538ad70fe2244c92240978c0209f430c8361158e2b2c04b8ac086c3165c4188361113a49145ca4619976e2eec5d8872f15791806432885f10c620cc440893b0c02186407484a703b60c7460c461995ee2bfc57d852f0e691806431893b113a219441992450b2e2cac2f2c7eb0e61165e10980e8837f1fd41d8802509261e94a3f86650cbe5644a7181c7037e06d415286b7059236942cb83c9084a123a2cbc5e50782290c2cb45e594da165a2dbc3c102c6290c22145b5ac2e368a0a1c71d098e050a2d8cf691906099ca3c45978602110a2c1c1f9030217ea1e4c7f5076200941e484930f490f261d882cf0fea564401283c90b2e10ac09596c30f22168c3ab8583085a34ea2cbc42b084a0d4c0b58345043204ac0a994810552165c2d1c1fb013202c44c24597902e08644b68a75054a2fac53e829c8b070b3c0e181b9018602ec5368443055226422abc61716c505e60bc82028a233ecc7d587831f69138628d820288fb5ddcbbc8e0688cf222439687292369117e22f84ed1365117e8c184d7215911061648806834f22840d3443d8fc210e2205c6a509290fa649691fe87bf16d44ba428d8ce20a321bacbe317522cf41b6c5e51c810d8e4cf920e864b1f943c7431b8f862972170ca2d14690b2e01a95d485530184071411383f2044a127c32504b908ee5dc963517bd088626185ac8437160cb6c8b728353086c11d41798a22269a0bac73d06da081a078c3e300b2203206bc2d902e1034e1d58a9e81730a64152408f811e02e205fc1c90ff6360205cc02b025600ac060802b044203c41d58d9a8057023c110802b01721f1c9d48201040a039407882a32c221f1c3e787a119d20f941a982af077e0ef45ad8d271bce5c2474f40bd817e361c60a40b9858e02f405c8621085600ac11080d329c605ba05cc08f0171035609d8a8e817300ac11080d505960d4c05e802b086218ec16793cd0de20884072824f0e1a0b7440a860901a605bc08a812505fa0bcc09683631212080c05880b905420aa4028809b081e4f3ca2880d7117e572ca7e87bf06ea06a40ba8d771896360c05f973314cd035e167802b08ce0ccc0ba80d70322169c0d683f50aae165a06bd4c902f2064c54986011c2e1f742b980d707bd05d61e3957282db0ca45d2951c817b023c05e41038b5a53f2075d1a70d6246a205ec02b044202f406ac0d302e902f60158221087210dc16582c728ca034c0b7811501aa02c407780b9054603ac150810329c6537401283530c1217b42f782a905e6014404d840f279e269c0b68191293216b405e8467035a3e620b6c17900560b3c072819302da06a452b85552e2618ac61f831b2e663fac7d882e11fe50c6e6ac84d5234106a601582cf01ca2a1c43d87b129fa15cc33a81a92d3653048be41a99f9a13547eb416d866600ac16788bf0f4e18042b987dd08ce295ca6480d783521c8206ac02b08720884069816f009a049417e80251211034e09d813d0b625b7a068c7690fee1e8205fcdc1182900ae047802b27d20a8c05f816d166e5374a7185ef1b2102fe015808f27d20a8c05f80b1055e09143ec81fb0a86152416781630132109c20d9397109217b431193cf08f900ae2a18549011e149c11080e501aa0fa401282cb01a6109c20d80d1016202e405f81df0882537420580d718ba369c24a831b054205e42b1802b0d2a117c33b843d14a9117e22f8a870c32233a205c0d301a2035405f808f07d2009405c844129ba109c16585430a92102c3d384670cee29540d695af0d2a2d5a205c0d101a602fc9cb85ed279e035404783e9004a02e422085430bde5144a6e811501620b2c2a685490a4e0b3c2b985a70b5e0d7c30081790fba21eca6483df8b46)))) (q (q (ReplayFast.packedGroup 6 0x241c000849d1bad0d6620f8766865b42e488080410ed644ac30886ad065a26f4731432da1721dac895827321c20fecb264135865a374415e82b521a21e3c1ab8135030a0d64879912d05461e523c7c78f06591e5623a901c865b42e43b58f7128ca0cb4884478f856a4344153876b1ee242e401a912d128a19c49e39409051104d618f8135185a0074363874b0d72523233ccdff0cf10cb68968945065a44ac3c784752c3640723c7d4f7084e1e0623691008ed710ac3b3d10108da44b23b1c6b122591a8e865826f0c5e44b441e8ee28b6f18bc633406d848a0abc5a2806900da25b226fc0770092071c0fd432ba97e0caa1dec3bd1b864a821dec3bd251e137c93a43bda6e6136c93841a98d4606a2102c33b066a30f203bc077035b0f0c1de875280ef284c3958a13035a0a8c10283e50162003403b8df502ee0c1c02089a302be11b453b4205855e09140b0842702c6110a0d6c08f035a0abc12287d9040a1f1c1de86bb0a8106b604785b70ec610944ed8301054606b23b1c30119d116de3e787c707860ef40b084270b6e1d4e04782d2835b0ef41e182d32a9a00943e787d5009205843a9812507ca1d8c00d80a50d1e5404a6e89d91bea0abc0fe85a7035a09947404763804a01146d94753804a02ec04382d8835706ac93692670f0249aa18bd031209e0c5c8484739811e1c1c5fc464998ca192239ac08f1161073e1a985ce837708640478707011a021c0a981bb039d1cc610c808f0e0e2614ada8db728511c8610c808f0e0e07440ea9429014206040218db288bf117c5be45cf811e1c1c10c854d02e205cc04681df290208642a6817102e6173c3aa8b11183a023c383808d03be07fc1d2873527122f222e7c54d0b9e1d1439083ab1a751c860478707043215342e7874502e205cc04680bb03bd173e2a68a630e4208642a68c1d298a1cc404787070a9a24cc10c8087011a281438b85cf0e6b023c169829105851cc60478707011a021c2e9821902a63a1c101472f81c20b4a390c35313dd1c5650e8a1e8c6f0ae431b470f9aea46fa379c18f099915962b282788d4b09842fb8cac8d332d5438a424f8f921f042df824e8cfb1b0c73c40898df20f4c0444587804a1be42c346758fe62a0231ad42d16221ea2315d5a911b20cec462460183e207fc0b845c78c2e593a2ddd6850b8d07ee047815d02a2348a0dec4f70e1d068e27481a3023506168ac81bd24be06148ec82690c5e18047da965124c2213c9c58ee2837b023c0fd92510c42538c0de41fb837a11ac22b846f24b6495428c9050837b434c0de81fb1f6a10ac92884ed085a49620fdc1bd21a607ec92a85bb24a218849cb84270026005492c84e909ae496c3da92568b7711b493041fb83f6115c92841fb830a476402b915904ce434c20e92532b42209c45c41bd837a07ec7da85bb083a49422ddc18523b220fc8ac41fb884a06f60de925103f6494c21585bb1f69186621381728b7706148ec805d21a645642ff8811109e16ec30b92608b77456474290d283f706148ec915904ce10ac7da41bdaa5a45620c2d2610c563ed48ac80350c2e06149ca953a830b186492f863d03f60b2416392610c563ed423a9051056a487c33891590c2e0af415382351cde23d41459255000e02440c290d308da1c8c92892470c42292c20e959f0b7506160248509037a06cc0c2462b8c32497c930842b08da494230cd2610c023ed40fd82b5243e0a9c8ac9651109a4e5413a86110ce20a2c00382ca8c03498430084751d064142300c15f08ea41442fdc2a30615165e308827510d259420fdd15903f6497ca3292530b063ed4a8595e70c8a26fa2c1c611065b09d4722425d82be54720fdc1fb20a218f412e82a3065907ee23a9260837f18f41a4825c836b22ecbd741a98eca549a0a1c0250c6a071205fc0970c0501be03780bf0c4606fa05fc0bf00de188c1d8802503aa366c0e29397054a004c0238d7f0286205c1d881a903f607543cb82a5036a025c01294e70792180c4c543c985665a620dac6d30f8a566c15c96988287188c9cd936906ca5a64369959a817f5374037c3b10f4e160ca7185ed009a050c1529739012e180c03781ff040a4df4acd8105017e0f22037c3b10f4e160ca7185eb036a050c1528d7f2e72025c9cd8597040205344c1806f086d165e3d38d8126ea38222c1c3b12e72050c1528d9b0f4e35fc04b94e72736180c1efc08f1315050e1d887a7038e030404b8a1729ce5ce494a81bf0bda4f0c4c58127891e4e6c20f841b2a21048e0918f10812f04ac1d8812701860f7c05d80250b06025c3a28954812f160c1d880970286049c06083df1d0e187c01282dd2cc6523414185971029168e4b793ce8b2f030c1d880250b2e074404385d28b2f03042cb45838762025c09380c101860f7c743861f017600943a182dd2cc619aca468283085a51842c181d10b2f07c410e8541854235921efc3b1012e049c06080c30f4e071c01280bb03be0f4c94a82dd27865ce4a738541091210941ef45538f8234122a0c1270762025c06083d3252a0b749e1973929ce10841efc48f1315061615d89e6824f023c0c283b1024e187c3d382a50bda025c0128e87079236041ef82910252077a1efc1850762049c30f87a7012e3a1c2f682a507923604169814f07510f2615b8552830b0ec40c281d38432) (q (ReplayFast.packedGroup 6 0x340804207801a081a101c00d04051e9615b96888f2b0af4bb54179801a05e23c7c2c92a1d1e066628cd118ee351c5bb43e589e60f923b9c00d12c65b6a3b6c6f70dfa04ca3b5c00d0432257a290c2252739088611085208e8f2c6466784ab1995152e2a586fe8e472d642548aa88d97023c3838aaa8cf713ac27680008c6f086402d45d9807a223a278c69d2b3e33621e1c3c321e2116c87343c389e243bc1e190e30bb21884a6f45d9a01e11d487844f1a1e213c423a900e89e3192c2788dcd21e21ac47b290ab006a0f0c8718c47000209046ce884f21ca4e2c2ec8725083643aa278c3c321c610a41e190e3083e43ac87886b10786438c02390ab0c2e439431684f10ca61c949c4800089e318b41f190f10786438c48384f1219a11d4712845b08e2403c87390ed188e03bc874800089e30f0c8718047215613c413490bb056a2924a8544f1a15643c477482a1201d0bb60128133053a1db417643e589e200021e1c46d21e10efe310939681a30e6c06842af88ce2ae48b14201809607ce04780c481331aa416940778e4e0002006c09900ee003410081f32c6618da0d6c08f0a81026604c8d97013206b415785c71ac102660d680751c7a06b407381ad00ea4fa404c800d04021f643e387d50d761074213866907ca148c64841ad801a06b433d8d0c835b1f6400683bf0f8e0f0c3658e330e4610ac35d81ac8e4734e42348d4e8d971f6400687c70d961c8c2138e5a8e471b2c10081f319d205bc17e82a48d97003433dc42b0c6f284c0d640998f8e527a006c00d013218dc2378d968c6f11b40064099816201dc04c45bf8f221e5c2df4613a15a42f40b582671ecd17fe33984908a1b015c2ff8725121a184a256c50d0959184e13788ac89935ce430144ad8992008c256460fa5a24d743c1935a8a9f2c945a344dd96de0e045a8417fa5f61e0c97e4135826a05fc27a84dd268514ce1078f36897b24fc3f384e509e64d4a08fc3e3023d100e240866f08050c8e19189d088c75194a838432862f118c9bb41c9804a380c77d411b8bee57f413040ff88ea02be818806708e2427c057909101df2ce49cb8013002a1ed2057c0af2032019c07790a50392426426b803d01fe046a0e4d389008e3d74257803d0c2e106c84080590e46417c17f906905ea413c18b860f06ae2e8c826411b8c2e4f1a07fc0f9276503be0579019007a11c484f86170236138c2a788e710aa214c41c88ff277a33e4b8a40afa9ba42940779081015e426421481631eba417c02c95d6815f03bc840804d29ba11c484f94e300ce2ce4057904f212217ac852852709aa14cc3de84371192410c187945a81df11c484f806729ba429402694e31672424405780ef0392413c07f86c3083e106c7ae9099006a135430984bd0a9e169c6e985ac8c27185caf788ca81df413c30b90690f06183c8268b712746567c20d841f21323d7407795ff2819183e30b86ca815f17cc8528067020a0bdc834878316a628fc057802d003e558c3e19739293e16260478b308a7702a433984508a6713f427f90910e8e51420f1c08f0c61019e22d806681df1354b8a402b82821f4c01540679222162423893310c1e311c99c861303c614cc88680ef032a4afc3c193bf233200f425993c7264a21449ed8067265a030429d8b310d5a5ef41508671247914ee0ee955e80cf162406080668a670094623804b1dea071c9df85af0b5a023c5a280c5031e028c04f8225192a23f46d841e385461622077c58901de4cb4047806681df24442c484712662311c99c860f1dea4efc2d785ad233214ec2e5854f02364c942af89a7289207fc0778e9282372fbc0f1406788b6466401e845b122211c49988c47267213bc3078613278e215441c88dd00ce4c949df8533032a046a299ce930b5e51242e184fd0a65019e42a803d00cd183e0478911188e183c15197388c1f180c037804b018a5f4cab3898a8b1311d450743c98cf618da11bc2370791146e3078e62803f007c28d45778b1215da23cc1ef08f118c603b88d4824704ec091437380d218c20c4c18906e51d9e0868b8c8ec7085c0478d368d470094698458ba48a162a0bec17d13a916ee11b89948783056c4ff42eb84720baa0a5c3c10295165e0218daa89631d0c68e40e581ca2a22015c02b0961146e0088c1088f307fc28d444d83221dccb68435988a633b4226432d84d6303a163c479231106861cf9412826b05fc2bf4001a25a1e0409a80010ed63dc420e910900b242e44a282ca826b00043b58f71065a00043b5813480030d6480e912b058e3dc485c80470002107c214808f2212448c383912d0d62116c88880a5125211c489385972b3e4e5c2f58b392a16446c0d090cb09fe09a45eb434b8696556c9cb459793160d2c9f7435988ea44b2163d12d0f2a0b1c3b1912a858f44ac2cb9109058e012c6e8912d21721a8c323807108b611c48889127014a24a40e19465057625ca163c2c706b1165e895859721710d6685c94650d4500063b3912d0f2a0d640008f7121721a8cb0d912a86b344b40008f71059e1ab41648d25221211d480e90b90b2e44ac238950700da449a196d0e104e242e209acf71026a432c13390b88003021c1ac9109065a1daca808a11059210a472c9123225a42e4895800104e609a487090cb068a096a000c611059e1ab47318d9d0b76) (ReplayFast.packedGroup 6 0xa8c012804b0836026410e8b451d2628e44c787c90db25a14a24421d85461a2a04cc2a30836029449488b712e2074410e94df0bda11442d19455013123d63e1939a8fdb47d47eb917d0fda4b5a442c88515b623d2486ce9305ca2e4a484d59f15c923ee000867b114523ae14982d286bb0b44475835c91eb2b2c57f833515c504a6094863691d71c9403395ba8c3310ac30c47b791ea403447590d5188e1eda47ac47521bd23ae23690de90bb150c4b547b78546000436f830c863b091c42e87b706390cae9e484190c860caa46ac4270885233e3c88797040d21fe0f68d349037479c95247d384da45022c8c29f1489163e41785878f7a0a9228ec223027e23aa286c26f0a19138600d8d0888b337e4b8b444b8d8e0c2a142c2cf0e0e0a1422c43e1a16213dc8d543b187c20f8c96d43af8bfa14721cac0352e010cbe2c785910b362cb214cc5d30f9908e611288fc817302e40b9897b07e608e4aa487c90c3e00941419501011a021c01680970532112c341423987e608e205cc0b90aa651fc5308aa513e502e62c383f3004a187c37b82392a920a0c31c82fb29261c740a08025065e339c2218ce5188e02e4529432f8f9210940438159194a294c5938b2309c108e63fa80250926081a0dcc3b10dfa06e404b8c40846f0c9c3228261003a1b1a0dcd4e70da608e419787970f220bec17a839507520864a4082370372030c15085e9005a0b941698cc1131508de10c94810472366cad582a5107a08dc169829313950cbe19782fb03a90cbe36982f5065d0ace9c4801518a9000e153800305650e560128512865f04ac10c83af2a9251844b8839528c61ef441e8043068e019419740818102206a3ccc08111f51e4e3cc8793040d0d9637b86fd06c91ec60239388828f25740a344e5a98a27b225ec7d304c10f96272893f097a0f9488e46cb8c3e1ec4099468f81da2ed2241c54328a1035e1d580d687d34e04132887f07d1035e2418333011e1a3c212842d011a035c3188c9c89070ccc1d5868f011e1c5424186318c62030c36548cb811e1c1c046808705b22552347c08f08521a3c9ff948710020b4a347c4290856011c047841f0666035c4c58a110d1e216c31540d78e0e021c2e980d728aa1e2416983a50d95232696a93c5248522f630f87430cd51f5e7e284751e9d1cbe811847522d119261e18d571b9116d64fc8206827b15241d5813c8983004400d8ab6869740048d885832631077610c808f0e0e5204370413d843204ac09e889d139a1c8404687310d960ccc0ee82190256227409e808d011e1c1c0ef880d01625404a4387dd018e01d424e84a91bba1cbc63641dd825604f410c889d0e62023c0ee9501039e0d2ca4387c3084a0b7426093c3091e325a1a5c08f2a0204ac09e89cd0e42086444e87310e0e02340ef880d06961cbc64b434b811e5404095813d139a077410c889d0e621c1c0468087005a03cc33194e7032a0d2c20f937f159e22f415082d30312291415387d727de2324b7b434b811e5404095813d039e273439081dd043222743988707011a077ca4387c30f82021c01681b90cc6539ca00842f178e2a8437493bf069617ac784848f04c219244588dc918b233c413487d68983539c215870d290e13043e085b491932b3c45d96710d9221349ca88c9217e09a488648c988c223d486748bd878622ec5fd9174917700f486d48b1893614ac582488f811e1c1c06e8291111d22b64c281830e6122761d594808253023c3838129029a1daa06bc219011e1c1c0ff806101b6035a447c1df04050736095813d891204f4a14821907561ce40e648898f825272241c483058d13c6210842709e210b4221457f8afe2224a808bfc9113023c2538ad08aff15fc3a94659875a57f45a68659145d15feaa98bff011e2b442558bfc898700b4261894c8a671fac489853289b7568c665413589b604d488a80008483090461944db826a15fc00084db22250b1e1638a1e90ff11bc23690448e2b05ac43f888908520b1e38a82c6911321fc0b58429143d21fe0b5887f08da0e6243fc46d10eb21fc1328273242d21a643a826504e6410a241c48310d221d423d887fa36609b489f4875a06209b480f4483873211ec241486984ca09cc821847b242d218e8188d8b22f12146805900904d24062424d5490636123c4c987fa80571b7c3d3400d801a00aa191c00d064520fe0068960907b003465646a5801a1a920ddc00d037519e60068678906f00344b14831801a24c20fdc00d03f5138600684e0905f003443f4283801a0a0a1b0c00d06c118d60068634836b00340da40b3801a02ca413c00d1929205e0068d1082eb00340ba4815801a348a408c00d1add12c600684b0901b00344b64479801a11e225fc00d097d201600689d28ff700345e94109801a04223f8c00d134d06de00681b68fd300344c643c1801a0f023f3c00d14411f8600689f48fb7003450247d9801a260a0b3c00d02cd1f5600689d08fa7003445d47cf801a25ca367c00d0d9d17e600685f88d57003435547cd801a20da3e3c00d10091b1e00686c68f8b00343ed47bd801a1f4a3dac00d0f991ec600687c48f57003469e47a9801a4e4a3c4c00d0f111d5e00687568e9f00343a742ab801a0aaa39ec00d0e79042e006810a8bd300342f445c1801a1702282c00d0a09082600682088203))) (q (ReplayFast.packedGroup 6 0x7442d2848f0ab6048c172808f0e0e0e9409585130432520409e85cb058a10b416695e70e2a19520eec12b043205bc0ee80c303890d2e1a5935c8aeb56ec2ba823e8cb3196451742378f8208da0e7c12b039d05260a48ce481db03b43b9432383ee0c8a08fc22f023d13860fc8816881317ac204439d873a1de2190c7ef06410e5600884e0808301041ca43c98d6e0f2200fc01d003d1a1e167868688f31b5423c43b387662e12389c08f0e0d1a8e4068e148d330e4c35146858d0a26da2c2c7130b09162e1e2858a804b009434c439990ea0e62141c61f050505b609f816c902f07b440b44098bee1022410c67b104107ee02481fa9037023c413432985c60ca2317c6a1062a2a4464194790e4e18bc44680008fa717f427984f7058d11f6281847c8bfb206c41a82730fa513ce3db84f304e609b485444f3a16a09948634235846a17dc2fe826089b313cc89290fd09b2445a279d2f109e631c2446c2731c560d9a2fec5fd0da627c243ec11b0dfd212e41e830a906b286c8da48138a9205ca38cc813106a54045f046598e32196241ac08f094e2b2a409cbe5011e12a4565421b970e086c5bd4779ab360b3c0dc8a60896f339ca2a428d8a9a1d520b3c0ed2db6028c02187730142027c3c493892c45028e07696db013e02843c48167176a0a34051952d096e13b422b910e896f115c997428b847e13b43db40a3854603b45a296db0122027c0508789051a3a4c5da877302ce49e497d80a3247650f425b90ff256a1de492786dd2c46204c177883505160a9c0498c54906b4e544268367260a10946fe8c5490273c5c5b244b7a1fe00f425b92f31daa03e441a8953272a0994139828b23fe4c141539506851b03b43b9828d176a2782146c0ed2db6027c050878902ce028c0488773176a0a342368812851b11b4146481381da5b6c04f80a102ce2ed403388130e5a09cc30b823d109e4e2c66b428d90260a8c9c88617078e116c91990f5007a1de49e39249109a21549ca8839051a0a2c76a8357054e4b84b12950f1119204e22d92e2901f3694152480b91ca2c4c576412187220bec09047fd8cbe29a236bc6d70e9d1fb665c823e8f57252c49790ff09de4c223bec6b70d951deea5c937e8bff5a8c38385fe8db319cc01686d927351bae4188a528d3f5adc01e8a848d371a7c34d869d15365a3a299c7011422192c29946e3aa0e5c8435d46d9815a080a352c3ad01111a2ebb3828f195d06ce54e81b32141040e2a4813d02051a1e34f869d2c6d1936a328641092918369d18da509161eaa2f9c31f0c99175663d84910da21b4c08940a78baa0d4c214808f008e009405393ff02a60594043813d0f3e0b4c343802d102a04f4a7e8dd3054a0adc3d585ac89b7128c66e40a7808e057c05393890615029e1a284290856011c01282f305ea0f0c04385f30c92029c96292cd22ea4b3c07c860d2c0e19348f640a78856107c023808f068a021c2f98ca503fa009417a82f308521924648864d19665ac4053959f01ca136c65d872509fe4b22053c0470856023c1a282f5010e0d3c17984290be6192420f8ca503fa324405380250c9a5ac40b2833300ea0b4c2bf8c4101925dc43be877b0d0e00b4345963702111a2e6488909054a02c42538ddd18e91a1e35588370549029e043816502a600940c682e912ae20fc01680a705491936043816504b60aec41f856b0d4917ce01288f902221aac01645d5808e4e240438025061a163e5298159029a163a2e5c173004a34ec02189548b3f16fc50545959faa11b47e4426b84d61bac7db456b810e02340c645698ec610145af453b932e0ad466044fb8ffa18d211fc80f1016416c94c823f08b6537c9424483946213ec52c438d86fa0c2a01bc041006d0e0601f803d24fd0d7e6dc945286431fac3f28cf483672a7462b41798ad215aa06fc7c30ba90316033935a8183043c4094073818a05ac0ab80df0132012c15180250182106c10c87bd184200b403981f9185d037e15180c50182012c9c493670bd60dcc10c82030d0e06cc616830a818b030402582a327125b02060c08f0096109c20d8929018a2d14050809f26ce10a462e85eb0a92262c16493d704621f1c7cd4099813203042a485a6818302642a4806f0b4902660bc80c1013205e42d081cb0b3e071c9b385f30bd6012c9c48573084e106c29382a11e2e0c8406f838104620dccb898f9b06660d7a1c0c98b091e17fc3e58d5b02220c2a1afc2cd189a2364b1a8c9b093a32c41c08c4884632314626865483ff0f6c40340df80960264190809f02f2072c1508f170b42167c0e393670be617b430485eb277e4e242b98427083612ec228853b01de567c24680df01e6027c0ff81950a4e15344e38373152e0ccc4868e6d10ba0b4c10386ad0fba0d7c78697130aaa08c433885950f065ef448d8893071a58d42418a828b2b000445d8d5889071e0cbde8c39153233cc6708c0727b6243c32686e310950d7e3b08c0106be129c5b3435f87865e2465087ec864302640bc81cb038e012c9c493bf03860a8478b880d043b0c34185810906420bba0bcc09926ce17cc9df804b011e2d1406289291d26063c04f821d02f215241af421d8b960d7c2a194488133012c04c81fb0132538c2f985ef0176120c10e42d997b22f8c2ca8bca843b061c6ea887d0f962ecc16c4099811e) (q (ReplayFast.packedGroup 6 0x5be07187192aa62ee43f58195004e5c3c5d5802117ae1c0c5e6852b011e2b2410683cf123a227c5f3889500f206745ee40798fee2292013c02117ae038c38c8bcd0a5606540b78be700f22f7c6808bdd004e0e3c2d7869480f305bc5f3802117ae038c38c8703179a14ac1129553177224741c283332a52160409f8a2f06522f743e48645032201e20b7c16f17be1fdc1d18bb9072e1da40108bd701c61c643818bcd0a56023c564820d0cb254a4afc86df0f4105be1d18bcd00422f5c07187190a56170c2c686592a5208ea071c02117ae2f34047972517be163429480e3142a1eb45dc8ba1296e23c4469821f11022f72071cbab179a00845eb972517be14a40478ac90127336c5f383a3295e2ee2010c0212e4a0084aa9853f044a05044ee871901c60ccca9481e70f5e57f438d809327720e5409688e906cd038e071808f15920084aa98bb904222f9c5e68599070a54bc44f8843016a06ba071c08f159208340109553177208445f38bcd0b321b9c1138bdd070a14fc1128141022a079c0b7833308261d6c3af8bab03221ea42f481172d42189c0714227870a1f943ae8331044e104a108c565004300845f38bdf179a0844297871906a61512108c02117ce0e8c5dc8bcd17be16340478ac9041a52dc47b88a10422151414095290b150a060108be717be0e8c5dc8bcd0cb252bc5d5421187462ee45ef8bcd0b1a52dc47b88a1011e2b24106833306a6162a010cbdf0562084447b88a100420ccc1a7952f177100865ef808f15920ac41068cdb17562f34b178ba1004212bc41187191bc254a4111838f07ba1f041ad4021842223b4470887111e223345e6858d011e2b2410696dd17ba06440138223142a0e3c3d4871905021b9c3d984f908da0082013cbcd0b1a009c5dc42b197be2f340a0808f0a5e1c645ed83508503031c78b8281056e0ac45cb45cf8256173a440c62705a5217e665833b179520a658c8af706762b023d7c53f1bf91c8609587208b1f021c2c746f3872625921bad47106e91a8618c844f20dd16166b685850b49136e30f83610d9d1226095848881cb023c64880e509b6327a2f9cb7f171614a45c14567981a346228dcc550d4105b60b695e686cf080c08586f284a346dc1b392a702d6057c9ac851b08564c2412888fb243620a40c2451b86ce4a9c0af800102d64d64046808702ca023c38393610a364c24128921b10be17cc41b8185005a03dc07d84d7269a042c9b385eb06e5146e9b08367254e057c0b59359011e1c1c47d892f030a159c2f9921a86cf1ebc199808f000222049b0827306ce213c9c587f30852108c2a49309263e146c35686549103021c0008425085a10ac9ac87ab02ee4c245b6869711463dcc13280f3030a4d3490d86dd19ee51223d7c33302c21ebc9b085750eaa202e13987188f5f10ac0f1838684a346dc0a9816b02be0594043800104a24c243d5856710164d822b3c269105909469ac808f083e10ac98f93610f9a09a4128884d1d09094645788792c3a231cad087af04a211fc27e933b269a0a9c2b38d1f0405217e0af8001236e202c9b0808f0e0e429c0b5935910be17cc0c280f702be000407d84e909ae4d7c9a680ef10cb117499d485fa6b24c2421788fb27e20612405d1b7085605ac984815f0f5654b23f9c5750f9f1d5438c47cd8c2e3f0a3cdcf6109ee3e2a10dd6d904351ba6a838e210de11b3e3a18a0b1179064e0c986ce8db71ae43cd87f9011e1a1e38f82d28c9f150c26545d395e209cc1388f5c81f7184407d40af815e428a2c3ce011ea5159629f8dd28a8b1fcc37c85448a2756bc40544b19b32356222bc62d0c2222321e3c3c72582115c95a4239a84a339c11c429993f62cd41c28b9a848f1e442d441db8256144a0e9c2910b0d073e1ad8ca5083a284204ec13d013a2eda064c707053102fe047870703be021c154876a813b02740e9808f0e0e02ec06181df0962021c016876b0d0e02fc09e8c89013a030c0478707017612c4043802d00ea04f40e982c917ea073c0588afb0aca03241a282e502d903260648c191356091c13e886510be20cc438888101d2076c18e4565827a0274061808f0e0e02ec2588087005a03cc0ef81d3059208642e987cd00ea2fd415181cf190e04ac0ca864b0c9e2844ac08c7f068e3064af38565048e22ec1e190c908da1e0cb3886e900010d1e1a283468acb321c3818c19135604dc12385648963027415181d3011e1c1c05d80c303be04f4095848900e631d409584890592086409e808f0e0e2364ab185d30ed60744258843328ca122c51444b1aac61a7416480970d721084a8385a50962123c2ad85b083a704f40478afb095232120e7c353038b073c33481ea813b0eac04e4183a072413c1349020813b02740c182f50db5060e09581c503a6514a04ec12b061a04ac4c2818303aa15cc10c94cb068a02740b58730813b04f40c3812b2852149c2a1809c8db704ac6cd813d130a060c0c381d50ae60864a6587310a4e150c04e83450db626fca49808d010e19143e74835926a369240bc9a5102d209e0398432902f3d6c6a88ffe8fdf0a7c186472187561c823bcca0b04c11dce04681cc8983023c38384c08dab023c32a43a5917646aa0aac34f025608641d29481027a023c38383a9058a0f7428985cb0f86021c211808d02aa016c2e9802d0f9a) (ReplayFast.packedGroup 6 0x4172007c4752502003c94844138cf642b4277918c8813465c8d78469205d0fa673193d9120e12743dc43cf8ba6337a1cdd54d09960c1a1cad39f07290e5e02093c6872b57d428885dc87035cf46544359973a20d2156c291118506667c18ff91f4a3d6207ec6b72cc502e6611833518dd00d601a96ef1031025e04b94dd017203f41d18198817303f404b808f0e0e03440df861f055a0d64092812d072a02e41c0866b05a618ec2c780dd052229fa1cac1bf0c3e52341c7c2c90de10e0604780d1037e187c05c96631ae10d661818096855b03f40cc423b9fa247bc96985c722ed06660478707047503f639d873f0cd2198404b808f0e0e03440df861f004e03f43f486f481fb53742189725025603f435285ae81fb5094b92808f0e0e247caf5819901fa0b4c181835481fb265c4c5409781a206fc0b980970cd2009a04bc1bf01a205cc212842b0c02025c0139455054225fa04bc0d1037e05cc04380fd011e1c1c11d86010c3e025cb3182c30559025e06881bf02e60234047870704761ae435b865f09261b2c04b83ad1a2e0a9207ec61f1089034630f874501fa0d640684123811e1c1c10c87730246377a068c0fd011e1d14386861f2cc606fc3358a0b0bbe18ec31c82dd01a10d862f9877e81a31c1c06840fd81fa023c383836081fb025c04782cd2a02192c36f861f06661d1417f86f70e0e1ff432f83450b821c741c080fd0b4e1c1c1ca88d88703170438080fd2a02023c383838f072a56a429983810ec624921cac44518d50e3ea8085a687031794b008f368227044ca2a43678c2e291a1b0c74504750d6638683610dfd08ee30f8a0b1c1a08ec335435183f207c4348856c8693120c3db431d8426083c55942b1870242b20dfc421011e1c1c2a4831d037e0ac41a485af0b4e1e443cb855b092e1d5c3b64349863a025c3a18e0d1416023c383823b09b50ac621081bf063a152404787070e86187c2c28c7b09221b440fc809712ed06fe18e81bf09b60c742a4861f0e8616143c887970eae023c213906f0e0e0a8435b8683047506fe18e84db0cbe4e8c227808f0a9210b421381bf056233bc16482a5168a37a49eb87c708850ac618e84db0cbe023c38387430b420ac20dfc31d0a9206fc2d2431d863a1b3c32f831d011e1c1c3a182b0863b023c3838427063a124c18c82a314e10c762a4808f063a15240478421163e0b4a198c3272df908a6114879d28250c763fc87430e0e108430f88bd2cc6262c31c84090f26036c42442b19c1a08ea0dfc0970b4d03f6aa485c081a3262cacf82d3091e264c1ac401b875a006a036c08f00d9006e07e830700360b140df401b81fa0c1c18587a701a217b4047801b056a06be40d82a480370ac400d806d2a8d03f60688c2d074e034461685ef1a2606bc04780d10bda0c7434382a505925a4c07e431dae72188404b951b168a07ecbe995070592009c21e8e3f131503461cd831d0f4e1b6c150839b0ed21e9c0688b2e863b1da41cd87a0836f06dc40687a685af5cb453341e18686212a0d7c3ad2e6d0036112853f0019065e58a84a9026f0e3c0cb8cbd026e0d44667802106720b5c66881af06622ddc63b8e411136220c0478b17112e21c418e857f113e210c0f086270dca31420f0c2d7035e0cc45bb808f162e02d43c041afaaa60d220cbc34906a2333c16b8cd10fbe0cc45bb808f162e089429f955318ee0d9c1c28e41113e210c05a8197035e078408a950500ea57621c7cc29071e17246288223068a0b5c6688351199e0cc45bb808f162e0e7caa982c507ba33243e08cdb26c6149c2968c8f19790e3e6148351199e0b5c66887df06622ddc63b8367071e5bc43c086a718a10e3e1988b77011e02d458b436786622ddc2b985932f9a332216bc2d72ace33221a8d72506930b5c6644331811e2c5c09e84a719910ca609588ac85af023c2538b1685630b4ca8397210c050a0684c902d0b6e4102072c52b01c908ee35c877c844f0e6c491421f851e2912086c1f903da0404086830a8423209c21b41a7828212220cec08f160504a6043808d025106461a986a482df089429f95d8827f0aec47e84bc81c707e4a9e406984b601a432640d9935e4ee206bc7130ff9024e09582192902172a013c0270126035c21693ff011e04f4a4f81e301da1f0c4f7854081af010c047863d027a08943dd8814812710b401393ff011e0b4c049829101b20894a4f87c10f860b0ca628ed90d0d028e14783930549024e212842d004e4ffc04782d32b3e10acb9282dd08a241ba03ccbb501465bda013c08f13161094acf842d0e0e10ac0468087004e0ccc0a980790e1a0b74586883f01b6024c83783191c0a123425d851f05a60f6c1a485b48127023c4c58027084a567c04980ec804f023c043842513161c1c06b802708565dec047865513161094acf950f08560fa206bc08f0caa021c046898b084a567ca87842d0e0e10ac09589550046165c06b977a812705541694079811e262c212959f08561cd404387070b9e5dec013ce930b2d00860108b3f027a2f7c04784a7159100865e6808f159200845eb80e30e3214ac0138bab00f2024c5ef4079804e2eac0108bd701c61c643818bcd0a560654aa9970f02de0ccca94813f00f22f74a01811528e901e607195530e322ee40138bab011e2b245e6807917ce166416b81a7129d))))) (q (q (q (ReplayFast.packedGroup 6 0x35542a483ab1b41005e03994dd002e075417f8178802f15340429389002e004c03981bf0c4610a420d94dd2c32383450581ed05fe0314229946b038107b604286232c3201cc0df8429083603141ac82a4818b10240628a9d262e42843858ffe82f301cc214817881bf15f42bb8cc2810b4e2400b80150026106c311851304365e5404296191c1a282c2288351038212540f680de861f3dec2ca8fd50922586c169c3b105a61654150807f1ea10b4e2ca8fd51f4219c41d88611045a11c423a845b1fa23d447e580ef188e01cc7e68fd71f9e0f9c36184d50e4a181c7db82d32e26195c7c842d39fae0ec430882c1061e0c7c7d5839507150b069bf8210849f586c10840ab856a093c169834307b20f6c1608641015501fe23a8611014e01fc7ea449188ea3d4220cc419012e310220ccc41054625ea1e6c7eb03160f3444d89372b6e30c456f84a1183d066e37387030a56066a209c6110c1645ea201d06b0c164094152964f0b0640f4459906487ff14447af43f9a2ee0fac235916c87d745ec1fc83ff07d6029c21b8413188e364c20194e3038e124c2f58419099219d4243c08f2b31104e2389176880745f41d883eb22ea029c7bd83c3061a14344a8913327e245421ffd61b07f311d481243eb87d601cc81243eb88ea45ea1dbc12b0a110ec696a83b125aa45e404783b720d2012c033847112524b440e380ef27120f0c964890525ad0ede05883b687af26043e743b7a5aa11d483443b188da4aca1cdc70700860a844b441398cd204e205cc0b906720cec60942cf873601941d582cf0e0e0b24a8595e70bd617d44f882e5011a04ac6cf863687370eac049842d08522b3c50881eb0756216c0ca9501059e1c1c2c7808d0432021c9b1889d060a00b432780f3073626ac253888487371edc45d91611ee645721c6cddd01390d7e4cc8c5506910c8e187962c81570c8c055820282f304ac1af408582f20214b0c853d18a9065e0478196869b11b4b94846b270246bc28c90b685af0d4c2a682d702e6011c21593890ea90b5e02683bf0a9a53743aa42ad811e1c1c2c7426f8c361f32107d59f00d104560118013055902261a9808f0e0e153404486690c421074330842b0b9e5c941ff8173284a01341fc80970e2e342c08a94b91386132c68d4115811210742a6842b19ce05cc310804d07f2124408a9425011e19a433083ff2e4a173c2b987070d4a16a42eb8571151614141cd88110de60e7c3ee86550c2a127c107837d05a60f443d1889b113e09144418843295609ba044c54d0eaa0b5c31182fb29722c441f5804d07f25c94044808f19ce10dc9cd937f1b8902262a682d70eaa188c02683f902565c94a16808f0e0e021c20f83ff2a9a276404442d78a9a1d543d8817284df2b642a783352b922baa044c487011216a212fc25f04de440c277931284df135c26a800084bf441498a84e3261d090e6398c588297020c01794d508623494323940526fe51941f0824304ea047c26783e506e6097c3a5870d2e6e0f5c2e682030abe052a12fc25f00e225e49bf83e1048609d408f84cf07ca081c1db855d02de12e41a685a900365232121c4131fce3d9c2778fde810700bc0b594d50106191c70d4083805e05ac041964c823f2e4433d88e28107047c33d80832eb5047e08f80832965047e90080838c7a386a017c26f09d213dc16b802f0106047c1c68a5a823f0a8c1c34083899e1eac1f285e708b64baa017c24504ce0b5c20180830f56133c0bb8269023e43e487e8027005e1adc35c87b50d5a1ff43368243146e11d4151901084871e0c1b3402f810600bc5bc8837010e00b408885fa823f1eac26783e5045e13bc01e8b9109ea132c212924b07624b6c07b86c500ba090c42688771012047c79780910cda19c43378357246a4b8c719855b2bb513d627a842525b513d6319805d09fa090c9fb884c8487090c3d544039fbe5d0c6ae42d782ee09a4133822f048a05ac30985b100823f8c6ae8fe50e9a108427a8fd91fc218cc02e82d70e1a150c2658cfb1f5a100c7ed42d784ce09a47f18fe50d6e1ae43da851f19f60b5a28fc26704d23f8c2108fd909fa231c79588b889ef13a4122851e89d309bc27484f708da1eaa27bc26702d614b427b846d1edd14b6236900689d3091427444138cf63532137c41304de11b485b84f7236d09be1f0816b0a5a09bc02b8177190646248c689b9231610843a680830a660b745e186291e7914ce8bf8633231608bc35b86b90f6a1ff4299850f099633ec8a9918108071b142014533a31619e45e14413a9b21eda1f0c41307c24612296c79b1ef914a61328f9e8a3f1f4c3f6842d149913a63db84f70fa61fb4654842d1f8d139e953927b08c24a2a26dc5af09b50da627484e7000105d63ba817506d20c2a288d03304ea428a27cc951236d136e2898f98897b019ca9843bd8b660ef220cc8bf0831125e30593a10aad124ea7181c70bd616bc0478419838e14645538b45013e527400688f508310ee627f84d72876235c46f88af107604741dc448d80e60772244d5e7011e10a428e82d283170f3444d89370315120e1ea8354889f023ca8d4095812a21b471744018bce0c62019c1bf02e5003e50087d7087a03bc00794e30f6d003e019800f20b2415438884ff00b212642538d2b080110f621e847508e64a7a21ed06108e2) (q (ReplayFast.packedGroup 6 0x7c08388010fea378c0608803008a04b409587bf0a26538c1df85ef00fe1a940c6837706f2041417182490b7617949cd407fa0ce45dc03f83b08183041c40087f5025a04ac34e8de3063202b6be981f2808b1a7400f82fd008a1a7400f863b01b6245c34e801f020e1fd4401880107da18ec01184410be65194be980db02560bf40568831088e1f642d5850308860304a6e8677087a1fcc38c847513590116022804d08860b2423141078d3a1aec02c801f020e04b40ad814f0d3a007c0928674820f030408384250cf23132060c42b083a12da05bd06f19f60c62009c0130b0e11d47f2406f941211b422d91f680b3058c278801702c2109c221863d024a04b414d86a10fb1005e09581fa802711bc2c3400780e6109c00380af29ba01cc213841b085203040038013271200447a380170eee1ac402c8f551e9236741e7824b06ce0bd4338866f1e9a3d5c15a8b7080b3256c02c806f079e092c05b80c9811e0a9205bc7f52a121b8a037d0290d620fa202cc6b10eee09d4b28953f092d004e4ad8f47024640ca003c0c12712004c00b87770852106c03994dd08ea0164003830f1ede3e240cf86110bb20d5c22e82a512123fb43408450800f016423a80c108365374073806f04ea01fc308969b0e82001c05b910680b311d406086230852005c20d842700e6400c8d9931b01ce016440e847308ba1bdc37c82a51e1a4d6c99b859f28dd030606484750192030400b879d29ba01cc2148f470836109c0e0814308e64d6a0e0c0c9002e1e7421484731ffd050e073814308e64c5a0a1c2752b11032606094dd00e610a47a3841b084e256c0648123a106428c7af83ff1cd20702064c073084e256c00b879d29ba10a47a3841b08e202bc10d907f1eb637941f440c1802e1e7403980c1205e11c481940c1885211d47c4806f8182039c9c48013188e01bc05d40c1802e1e7423991ae80df005c21394dd07d6313c03782a508e636948d7859d0f2e0e5464984a507cd01be037801681775bdc6238a0308ea116c815406b857a1d4a020c0610746106415087530d9a01040b5834501a20b02031c213072901862a48041988e0bd437b83010082034421c80ed106e197426381228083010417a86f70dfa0c041518143018602ec15080611c6a1a9c00e806300d6105420b880d27de0794099831b0d05018e71a86370a4a1d943e895490d0620342f293ee80c3010437b82a3018230bc02080c306020a8c0a186f70386168440684cd003a018428788cf057e0d94064406180820a8c0ee804105ea1bdc37e830108320a8c41b8143054201840608c2f0cba0e8c41f816b0f221e5c3a982bf01c2278c25f406180861a9c0318061101a5522020c00d0d9500de01b804105611b2e1a2841907460a843a9855d0d9625e4366ca4507bd1b2e1d186fd0dee10641508753000603b418085432a2220acac940ab80ce4d52047c08f01551ad63898db6879b023c1e643b7811e0eda1cdc08f07350d36047834c863b023c18e46a78e2626a2352c08f1b11044e389811280f3023c03c44858e26121234ac08f10511a460478af28d0f1c4c3b6467b8e2629fa064c08f019119e638986ea8bab1c4c2ea46758e261b622b4c08f0ad119ce04796368ad71c4c2b54231811e08c2336c08f11d50ebe38983ae8cb3023c6f441b9811e06e232bc7131b3d18c6047863083b71c4c0ed44c38e26130a1b2c71306c9195604788b08c9b023c3d24645811e1d1a320c7130ed518ae047862a831b1c4c0c642838e260a0a31dc71314a518de3898d0688171c4c20542a9811e0aa22dcc08f0b7118ce0478ca68c53023c566432f811e0cba30fc08f0ec1186e0478ad88c2b023c61b4613811e36fa24dc08f093515e604785788c0f023c40a45fb811e2aea2f9c7131b5917a604796da8bcb1c4c33945df811e2ad22eec7130d99176e0478d7a8baf023c4cd4509811e14222e9c08f110917463898a508b9f1c4c51244bf8e2612fa22ac71308a9173604788b48b97023c46245c7811e31e22e0c08f155116de04789b48b6b1c4c49545b3811e18522cbc08f0e6516560478b4e8b27023c46c458f8e2624522c2c7130fb5160638985da8aff1c4c4aa457d8e261ad22bdc7130dc114660478518880b023c2024577811e2afa28ac7130a2915c604789288adb1c4c2eb418f8e26063a2b2c7130af515760478b4487771c4c1dd4557811e3a4a2a2c08f2b51079638981e483bf1c4c0ef402d8e2600b22a0c08f158514fe0478abc8a7b023c57741338e2604ca299c08f15a514b60478ae68a53023c587451f811e2c22288c08f165514360478b1c8a0b023c59044fd811e2aba27bc08f158113d60478b1a89d3023c56e44e3811e2c6226bc08f15ed12e60478ae88943023c648449f811e2ca2248c08f15f9114e0478ac68813023c5704403811e2cca1f3c08f15650e560478ab08717023c56a4381811e2be21bac08f15f50d660478afe86a3023c5564343811e2cb2169c08f16010a7618783b104ea0faa10dc6b101fd07b61708a8706e9006e04b801a838355049b841bfa5021d0495141799f36025c0bc8fc70a523e2a0bcd73f0701031631186ff272e011c0098e0d002e53746d480d105fe023c3989429069e1744152829d05921c8c1f582d3076201fc2014085849611d47864017802e4e24009801100e6) (ReplayFast.packedGroup 6 0x41bc10d84750436152410e881b0e560884188950105ae057c39287191e1a0bf40644221a9ba219210dc549043a086c110872b1036537485382d702be02bc39283ff0e31088640d906e8437206c837872b2a020b5ca6e8549043a206c03394e30436116c2f78137211e135439290850936045ca28421d90360b7a10ac7bf2939083e37c8754815302a441f41fb8666052a0fcca450ea5036ea6485b32c6a0dfc06d41ef8df20f4c2a9854d1a8507468f684ed2cf102fe04680be82e305c409441c9996e100a0e0c3eb17f506ee095857e836f1da4113400d827a00320cfc7d1046d0636128900683170eb40e4418783de0872045c3830115060631881da828b0514110402380460bb20b8c15f0375050e2f782348277579cab741278bde0eba04ec1cd01330d1410c812b024e0eac1858099073a10643fa83f32b6a1b1a04cc12b07560c2c3278353068a048c199813b028602740c08dbd013205c20c0c719173614fcb3e8bbc8287048c1d5813b02860604095830b0c9e149c4e38353066604f4b1a8171013236f438c8bd51bda2f8a04cc3ab027a02646bc4171825605c20c0c13b02560eac185864f0ae605c60ea848d110d050e095830b05aa149c4e38353068a0ccc09e81432c6a15cc2bc8157830e30ba0a1c50d0a220d0c2049691275a562a09dc127003204f40ce4127875604ac09e8753024e1c7c4c28187132e0f7a093c75302560c2c327815706a604f410c848d024e06dc351880d100e1cf444386a90b2d049e07083de824704f409181270ea60734210959f07bd049e091834501a20864095865f0032199435b86b907562e040e682c90fc2055c42e8a330d4619cc142412381a204f4095842b004e046600c8333033a020c2e5411380a20b2a083c12d009d018e202806281b7153c29e40638ec6018c2b440d39342210428040cda6fe083a061c3eb22d902ee19b818a816f108cacf40adae6e510a055c42d11a901e616b843480ef567c43d406f8df20eb4183406980ee1eda007d77b083a003a022c5310b96151426d8c4702ce119a00cd501008a0fb41668069003201e405680b70156110c0378527094207f425381cd01a216bc289831907ca0a8c5ba9578816f05042a1951129e902b603c86650cbe025c690406f80de02ae03c866507da1a7400f884480df0064034950100de02ac0ee85af154502ae151831280df0064034844300f201142108c4d01561084a2a80d10cca197c16695010d3a02b42d2844501ae01bc18540ad83f225c428980ad2afa1a9411d40ad83f23504185856d178902ae03495010546293a03cc01900d20b34a8083ed0d3a007c3018a11059210e4ac08cc708c6149c19980ab075601e2055c01900d20b2466383330872149c34e801f08c62844ac08603059a540402283ed015635e40ea80788157006403482c9198e0ccc21983fb0872055c0b485270d3a007c2318a112b025e0430182cd2a0201141f682a100f2195c06195a5030219040e8848b0ae635ac25783c7145234fc5b3865b0e32187c10a850680f3136c28987191a7e175c2538bb717c62cf45ea8213070a066a037c6b90e7900660228019084a51544f780d10cca197c69080690032109434e808d0be6540403785571a0501be0228019084a51544f7808d0d3a17cc0f88c4d2a020334068842528aa036c15189710976169422280d70dae0c2a02dc4b52285006634e8603011a01a4a80801f00321ad42f2833d122e163c223883f0b4a0b3c03c40198d3a1aec3ee8a112b02180c046807500d20b34a80804507da007c09d80ad00324e6c24780c703e2108c0b88333016e0eac02d80b101a65e044b88d6b09962e4c356806f015602ecb598c80816f1a7430180b6803304ec34e8603011a01a4a80801f0032122c32080b78b5e01e603c83188033284404680ad004601a4217816b098a0b3ca2a81f901e6560416497810d3a180c1668045003e041c2f78625003202dc17c85e9054902de508958100d201140898305054602da083c16b059e51540fc808d2a020fb435681070232044c1bd96190b01041e0b5864f1aa6041c09187b709e6112431787188247149c01e812308921c5413141238fa631f2083cacf190611243db948322b902b601182c914221a74046801f068e579a03fd34f09de4d72034c04500d210a420f94550c020ccc063842b0d3a1aec3ee808d0be603cc16d860300ea049c166950107da11fc3568bc7271217ac30485ed06e6350403f80b101da0a8415185a3032a3c5c053857301de02b400080d3074902b60ca80ad01a71284253838c815b02b42ca84a7150502b6121825f19e21344b0e911f1172215c5d6407f811a4e241998429085601d403f8475015a1a7c9aa91a91902483a056c4a1016a03041b0407f815e01fc25081fd094e3774a51885109de31d203fc69f208232048164069808a01fc20d94552b3e240c056834500d102b634e801f008a049c056807f084e0214022807f083651544818333084e036c0fc869d0c06149c00f8127015a0b34a8083ed0e320b6469f80d3000e149c2d785d70696129c3738be280ff0fb402282cd0d3a007c09380ad2a22515420e80c11a4a180c20381732a021ab47a3833300fe136c0fe407f94ae0a0403f85d681830eac19440ad8ae201cc39c407f81ce11d47fc40458d3a04ac09680ad0d3a))) (q (ReplayFast.packedGroup 6 0x8dc09c834500b2149c00a800f086e4dfc067400f803a003c83787b100b20054007801d015e1c94128847508b6423a02cc00f003a41bc007801d05be540400a8059000e132409c801d1b9e02ca02cc059083604e40b583d5002a003c1a282ff0132035c53780cf2a0208c206bc0150c061aec40080b3801e16bc28981a680b3003c00e82de802b540409c801505fa03444bd80151bc6005439580b3002a016435c86b70272034400c819d07ea1ed406b945f0ede1d3c28b815f086102ce00a80590d721adc09c80d10032067440883f4802b046435c86b70272003c0d18427077e005409a80b3100a0b34a14812312ed02ce0d181cf0272068c213841d0d6e1ae409380d7077e04d400c865f0c42034400780b30ede157c3a789eb08f2193410183d90246062c2d74135834600640ce84270c42046435c86b70272034400781350f6a02cc06b876f285215ba0d3c01d0365068e007801d20dd046609c80d10856046209cc2cd0032003c00e906f140206fc33481391422001c3a8400f8032003a067c01d0109003e9d1801d049a0b34a808063001e0d4c1a282a506fa0b241d683930666164c2e685451e6e1fac44f88971132210c4388901019e1264253852906a214b4197875908ea5782067c1a30c66033c28f41a3893a2da462486e5196102ae04680870b6a20fc33980a8801f003c16682212a02068c0558f9a83471a6c0079501059a02ac0d34195818645cc7b983c28157003c0f5862b03c1003e0ca86690156068c221800f059a1ae4a4e862a83470074a80842b059a068cbbd41958f1e199411d8427032908ee33282c90dd10886a8085ca83c301d400e814307e25dea0dfd5010c55003e3328427001d069e00e8d290d76200c400862b0b96072c1648f9b079e519423a80e7037e1cba054c0a90d69003e00e800e834719a4315400f801e08fa0cdc22108ed065604b82c9088618f4a218a3d0e9e0e3c19380590611055e46785ae817f0a2c0a1401d854600740438157085a02fc00c8097061a065400e4157854602fc0ab82cd003a021c167950108325e041cd81670d4a0fe20cac04302b205343de82c9055216120abc419003a02fca8082cf0b5d02fe00e8837003202fc076801c817f0b2405f40df8fc2078200ec2cd003901165ea8bb70e32066c5f1401d808a007409180df008a0a8c00e80d100320ccc20c9501103616bc2e5819d0616052c327888681bf586c00e40cb88b2019c13a8269034d0076022834506a60b3420c80192a0208dc00e80cb01be01cc6b685af0f8e02745058e0d13924f3c786845904ea019a06fc0cb2a0201141668419047610e2065d5010546106406f8156803b5404022881b059a106400e90031eda3e1c30b803d278e215441c80cb032a144c7fe4195808a0b3400e881b1eda3e1c01e90030c2e4f1c42a88390196540420c85ae81973e1c01e8195013a032c17a8fb0803b08dca808019008a0a8c1a28353059a106400e8269034601cc06f81571ada16bc3e3809d141638344e493cf1e1a069e7c984611f29055e11b8045068a0b047cc40df8ae6144c0ab80de834708dc00e82692a0201141a282cd083210e411d87210aba15c4164825b1f323c342328f94803b54040d38045059a10643568f890c16068c48c801d087208ec3908f850ae20a843c39146803b011440d8f6100320a8c0b4854300e63df47b98f810c9e0c2c62a82ab003a0b2432c41a39f1220e40d1807308da3df20d1c04510363d84a8081a7059a106421c8f8303463e1411dcc47013a16ba0d3c1a7046f540400c85ca842347ac2c19132834f011415183452e260a744b340ad861e09d41d84045808a153409c804585460b3402280ad034e076c3158d490401069e3cf8073015b345416482a3012e586c22186f100b202b2022c2372c36084411b841b059251947cd82370476106411f8493118207f40d38019008908ee11b807302e508de22182c90546106454a806d04b64f5c2f588d109be071c11c85ae846b54b48b442338bd64d9a113c0a503e502be25e8067062202ba0f4c32b26fd06ee18182ac81cb039411941819bb21d4a0a1c1cb01124574bbd8167027a0b3c1ef82a30302055405b87528113072c0a18429011207a421581bb08b6311c67e41bb808e06ea0f4c04708564e2423a80d281cb03942cb40898396022400c842b142239aca808544811307a411380890935089ea7e82d7046507a620f959f0ea64ffc16b848683771a3c05281ba8287072c21481cb08564a8c20f92810c5a08fc0a1928922d2184404387b1031a1d542ba87f3073233dc0f480ef2522135427f943b0a0a236c25497b883d308fc94f94fd0b89050e0e5842b044e08fc21d841f250212040a1839900ca33dc58582350f6e08dc11d929109fe07a211dc065083e33dc1594237847e072c215818d0eaa15d42778c98846b107c0328cf7250208fc21594dd0eaa15d465184ff2522046ca28414388561fcca6e842b0fe6188c20f928109024a8c11f843b22d2011c3db86010baa00f411a91e500ca33dc0a18bc109fe4a443f88bbf044a525cae342358c223924ad042278852072e1138fb91f8a11c422d87d71f823eec62380ef0ae214647e38fbd032a072c3db830f0f0612cc7bc42279f8a0fc42368fb88443205c13b8a18843b144c2d78676843709d48fe40c99036) (q (ReplayFast.packedGroup 6 0xe8c2d741218a9204840c584df0e3d048609084df054904860908097060e108448483c9025e09dc6f18d130aa62a92097c3550e92198433382dd0e7a04ca090c0970242012409782a5051e062c1c885ae8243025c183842102c2070c147836b031604846f141c3854a113434c81c717a1006600c971283470ad47cd4145866621ccb4089de81930324186414186e234b2081c3330256086408180b7113a232a08bc4ab026d040e19985d08037006c11d400d801a040c15f81ce82070afc00684a906e90326bc28304816b1ffc0c540aba81648e2006d567001a040a045c1fb061901fe333857d0006549a006c5490116050400680b50191003612a854901165c9403f8145001a045c09e802702be02ac033865103f212741104145844a4f8c0468087031e1ea46e3818a801b022ca56822504aa00349f18027011a021c1cc818f027e062a006c08b0a92003405ac0b50ab653f205ac88906b502ae0a08215044a045cab3816f098202ac0468847005a130c4be8144801b022cb92807f001a050409e956704aa032401380af0ca207e40f281a3026e083405a859b0fbe1b9ca8c825103860bd44eb408b81165c9403f40c9958a0324a61408b81161524ab384a904aa1944169838109ae1a2429586e726aa025c9ac408baace068c09e81e50b3607e405a820d026e5c9403f87df0dce022c0e186270315095601084a90a7d090638f818a847f08c43f34211a5e63f9498290ff0c7e4c2206fc30d07b60f6406f41e18aee0082015c5730055046ea1680971a1503e638283390ca21cda07ac0bf0395015e12980570ee103be03391b2806b0a741f5830f076200d410840cd8b22062a03fc3590952078201fc07f016e10bc1fd806907c20abc05f803f019a04da01fc34d01de0f84709803f047e46da01fc03f07ee229c9c588a911b623fc33e86ed065e1afc36080eb0d621abc35986971c161e6407a850b0a6903be8c4846d236501fe07780b700d20abc03f91b32c4603fa03fc309061a107c05b807f232242dc31683b923460e4c08896251bfa146a03fc309083e02dc35881370486044436e807f099503be20f80b700d20abc70991a9235642c48d3918f0d6218b4329890b11fe19f48ce83090dba044420f80b70a3601fe6fe962c80d302fc05b807f0aea01a407780f92c4602fc05b8575083e03fc39386b108ae4c5207cc0bf016e01fc2ba80ef01f2116c1a840f9817e01fc39680b70aea03bc20f8729263a01a401e826f0236581c12080f301f203dc426934b030a21e436e82d924320c8c12a42d98636047e010959f0aed046e05f807f0e5202dc2ba80ef083e17f418d959f068503be07787290e5a047ca96930681df046c393846d25f901fe05f80b70eaa01fc077880b0237047c4f240ef80fe02fc05b8755061a202c9aa82a301fd01fe03f80b70eaa0c241868719049213cc300806502360e4c43f822511fa20f203fc0bf016e1d5416c807f1016047a03fc0b700ea13bc0c683691016319403f80ef08b64ce216cc03d016e09bc3aa93c710aa237429c85c305b10d46394872d18ca0da499c80ef26b908fe3588136846b01d40a1846d22d106ee717839f037102fe05f8075028608d403a846d028502fe03a8143016e08fc05f84eb0376021c03a814307e219e427341bb80ea02dc0dd80be869702dc2178bc917d101a63db800100d21ca488f43438b8e04da172d12f0a6e016a0b6d0b309b209cc1a440cd9836462a05bc33d02d6108c2168715011a15241428795016e03342f982e502d90cf62a4826286631fe41d4941315010cbe77c87271a89064e0c9819c865719dc2e542cf859e1512141c12319fd08a63938cd683e30a4c2f841b9854e062a0c9c2810b320a6a0c0c7a303150526b92826280c32edc5ea96d308a5003e3cb879d02924f2c007868f188e01841428365088a233c14186870c8610ca007c6f70dfa05243c887970f3a0a949d1946f06ca17e424a959f121207c45b882f507ba003a0a4c18100c2169c0dc851900825bf2030c32b00c208a42ce8da529ce1e5c9f78519014a15749e187fb0bea05240c9406180c20cae2ce81818f3a203a007c00f030101ae007806a81b7003c06d4077801e01da047c00f011d0c860078c34863b003c18e431b801e122209bc00f026d065e0078196804f003c0134021801e0082072c00f01c90c4e00786908623003c19042ed801e16220ffc00f03fd0b76007866c85b7003c32a42d9801e19120d6c00f03590b3e00785b8859b003c31442c9801e186a160c00f0c290afe00786128567003c24d41c9801e0722158c00f0b150aa60078c3e8537003c2db428b801e357a142c00f07bd0a0600785b284ef003c3864263801e1b5212fc00f05b9096e0078b588493003c243423b801e523211bc00f0cd508c600788068443003c6364203801e127a0fcc00f092107ae00783e683cb003c5b041e1801e322a0e7c00f1909070e0078c42837f003c1c541b3801e30120d3c00f1875068e0078c8c8327003c0fc418b801e1d4a0a4c33104c104e62a6817280b3005402c8a56826b046c1774127832600b208cc1e50d0604ca06bc1c30211033e1a9875480b3016463140b3829207f204cc7190bf6150202cc527048609a4632401980323c3200ec5a908f900663c180159ab23654258400faa02006409c83530a8a) (ReplayFast.packedGroup 6 0x334c0f885ce80130be415180088107001452693f919c50026178800880b70a9c02b40098012016c00286c92a5a215404188ab04e2286405485e7087d016e30e8005006e4dc44168855115602a4200805a815326740de82d08107205c1fe85e71ed10026004817717e221349ca808280f702a40094009800a05cc0bb8005006e4dc442a8825045a035421080130fde02bc23a80e700f637ec96e800901e103560bb8005006e4dc4427938b08660c641c3906f2ef60cfc2568229042102be8088b0720d902ae7a98fe51c5e3e8a023c047105902a6138977a8107020c138905324f20a7c0dd9222810700147a98fe503760a7c7d14069800a050202dc46f11dd011e410847b0f550016023805b05ae00140c382a702b2053409286b50f7a20bc04386790e320084051816102be0ab418187f301a61ac4a05845b2479016e023816102be00140f18027010e0ab40a487190cf20c0c1ae4047808e00140c38345004e016c20f811e80b700140b5842f02a605940b5826303c253f49b48cc10a76183405484451a95011e01380690106188c023805b2ace02dc002822503ce021c43f8601293a5c940c380d510fa0aac3e18d53111e2562041c05b016e009c002822503ce0234043887f0c0203543318187111e0d2a02dc00504c500ee1a9807080471c7c51d40058046062c02d800501c201d405b808701ea09cc013803b020619e4057403b854e00ec163405b800a0d1402d816b1791016e011815f06660014070805b054a0bfc04180a7831629141a1405b8046062c070800502be05ac15a829f00b60c2c04b8167204e11d40d9405b8d56008c0c582b702ca042435a403b856a4c14055907680470d3c064400580460e7c0c580b70046107c05180e100ea0a9c002829f00b603d40af82d7001a0a7c1d682ff05e20c44053818d01ca03ec90b90a322524c6c92e803b2ea903ee13490c923ae483c07b84ef01f5039692182692391029e13780a708ea2144a51904b206e413401e8d66814f0034338940b10a2528c0c188e701ee1b14426885311764e5447f8289128e5bc202dc33310d221d4a05805a800b0b5c20f959f001a001419d82b2800b0aec15a80e1008e008c20f959f048a021c05b82a7001a0df403a80f502be05940a9883f02e215ac0c781ab014e0bfc44c86111202065c35a8091108e0eb470d8345282e04ec16f85bd000a08c49e394fd109a15cc9ca80e51c5a116c07f923e832f0034011837d01c201d407a8171107e0bfc12280a702be03cc09dc047010e01d407a841f016e33dc0708e1b0bea115416f80ff00020b6c07d40ff8e4a0aca072c18d0e4a072462d8324814f09f4bb981aa804703840118241016e1c7c0cb813a804703941d180a3083e03840729553058a0a9405380b701fe0a5435a856b06520d54011862305da144c12485af0c1e4ff413487831e29008e14b80230bee0ba42b040ff854a554c484828481cb029c20f80e103160a941478291056e03fc199816b02be059416b959f02521ad40858ca50286559c06dc0e501b60a020a1c00d0b82096c251807e81ff03841f88075028609cc05180ff0731059ea96810304d237cc2768362820754b46fb84ed03610386081807501ea010c043815302ce055409e86410316038414241b3984a4c120d5c3cb29fe0c72081c10302cd069616280dc819302dc1cf80c9032f0ab428e41878316045eaa982628057085c38283372bf200acb1a40dd81ba045c0df84a70365045e06e84a5095214ca08ad0b5218e099c7b640fd83a20f0a06fc09706121fbc4f7946b2da220f202dc05b05ca09cc13291c68193088c1cf83dd01aa1ad4156936f01910376aa9818a80e301c401380de80e3009c05180710a9a10c203fcc2b09b901c621081150842046c1aa818b01fa009c04b86670146045c06e80710e3e4dfc02482e712ba029403f40dd820a1c5c08d818b0d16222c0c3804901ba06b20c3c1ef054a0b742b285470d4a05d62b3832d0515045e04b8306822b009c67f40fd804e04e206fc139053e037c1cf82f7031652e466040dfae4a0a12051c0df0c420b5c11d80fd022a028c215839f0f0a062a08ac29f01bf0b5c310823b012e028c213841d0856037c0268ce7138204544ae8306822b10ac21380a30c4208ec07e8ce704be173c13b8097022a088c1ee936f107a0c1a06fc6190147034421386210856586c08b80a307aa0f6c24182a501fa08dc13b825f0c721d5ca8880df0722075c0ba40a3ac36062c051842b084e0a0c0cb841d0316567c08b961b01a20ccc3108353047603f411b82770f4652b40c38ac500ee0a04072976501b7069406d4197884e045c2159510822f586c20e804d05fa0a94047834f024a0c4c1e04115822a062a080c63b02e5004604b801106aa003414581ab066a5b0c08084e909fa52e43d682d506da12e2080c117032d004604b81ab026e004400686950956217a008c0970356088c1ee87c100224d8c0f28bcb19960ce461340118446025c31e8373061a0404162822307ba1f0ca839465002217cc0ce41e5812e06ac09b84ab09ee13a419c84e2839f04dc66684ab09e9070e26f81c2838f4da414241c3867a058c0908161038e0bec7cd871f0a92070c0c541c7824205841528f9b060e22cca6e843283870cc46f1412182c60482097c783071104862a481210256)))) (q (q (ReplayFast.packedGroup 6 0xbcc17a8241054a09bc7a382b7051e4f1c42a88531072209447f8345013a589401a9567044a038441e86bd0a9201f400a801900b21bba03eca87061e192408e807c806b062c0048089054a0a3c1a29625000a0bd404e835305e63d1c00180a304de4f1c42a883905720904199803501ca154c3d3942b0ae603c4056806d0496016465f40f18e3207f401586491a7d0396b1282f505e6002400180a305aa00140ff844b01e60384b1580590c922d6c05440e1878601b45434035801a0ccc1a9800505ea027403182b1113624dc441834503160ae415b80090006028c16a85270f8e13840ff87a70ae6106cb1a8543006a277c62f8b4b01f20c82044c18b0012000c0028089009a04140708225054a223c0fb94c281c3022417d8003009a00340c5800901460b5400282a50e3e09bc16e81a3051e0a444ae82d70256014438c802505960c3cbb081ca811300240018005061a1b4c31180892ace152c0b940898006002418686230316028c16a8005054a1c7c16e81a3051e05cc30285cf0a4e02a40c8841b0e3200ac01a4049800a09cc1388fa92816400a004c2f705e200140b9800301460bc4151829f073e062c15380490112035c17b87b705f209bc0028f47278e2154412883900fa219c20d864f0011035e00283cf04ea4a8ca05922681ab00143c2404985ee0bc4002817300060e7c0c582f105ee0124045c41b0a92020eacf862a8093001409c40098cfe0472001c0d701ca001400193f10861000e001809701ae0bcc06a800901ca022ca9680f1000a05dc1cb885311fe21349ca8049054e020c6ae80e11286178c36180fb2c4a0d5c14782890e1d03ee0028fdd04ce47e2078c34501ad039606b82f301aa000c04b80490e9a09dc2a484212b3e0d3c1a281690c9e150c4fc80e5057a06d400d836f0462081a072c0050b62067206bc0090006025c1868049000a035c162898902565094072807101e103960018097001201c4072855300362a92072c00301aa00240248097061a001406b82c505c608e4038812b01ca095c38f863b014a071a072c00504d62d6c34640d78006025c00480d5061a048402480050842193cacf83bd0685035600180970092002400280d705e605dc1cb834f068a0d4c0918853001a09dc47f80d528525444072828f2ece0a946b987c90f9606b441693f109ca4e9c291822501f50396004962505de133c0798ba71676581c1bf83c281af000c04b80490012001418689890256035c0729425058a0524078c2771a260a3cbb382a50f9606b42ae97ae81cb000c06a804881af000c024800501aa08e41314025aafe2a940fe8025015103562a4842100ed02b600280ac80db0014078400f948a172a001c00500060bcc17a8009001e01b4045952d01ea4fc421a406d801e0124162800d00060bd41798acf00120014010834503ba035c26784f7167610d49f884a301ca2efc1bf821f174d003e024800500062b3c1798397109a21e417a800900da035406b8dbd2a5a003c07a40d7822229ac6ec962481ab0014001831f01773c3423680f480db012404c82f5000a0bcc153864f0206003e9f884328007001400182fb02e6000c17d8049000a003c05d81a303b20aec00488f9000a0764034952d02da0a9403682610b7e035406b865681ab16b42ab87088177003c293800305f61b7c02482c5001a0024002946b03b62b3c04c85490a86153438c80bb00560ba4bb386270aa2091c1af8337053100ae006967b150e00ac4ef40bb8042001418780bb284212ac5cf40998a920a2a007c00305f601240048005001e01a40ec82bd064e076c290952d02ae193c0b6400f85c6149c00182fb00920b1400482d5000a0084a3581db0a420a2c32785430a9a1c64054800f06920354aa493ab028a12ac04c400f8bc2233c00781a9004902a60f6800c800701241628009000a0c340848003012604b40548113034601a44fe88f909d6134c4c382732695044e3aa82c5001a1c641eb8625086a4dfc08996252cf60cdc4c34113851e0baa054c005284a024c3aa800d2a5a044c22480690aa22d746d7400382121d54004830d020a0124162800505ce0b8c049812d0472189400180a90346076452a89fd054a09645ad8509023102a600182c5000a0f5c54384350152191c34982b50e3e029408c4113aa5a01a41eb80932eb90426004830d03860c5402480050a9204240a8815d0c9e074c1de8b6b022618ea084d52d00d20a2a081d4791522094c7b440fb85ea07f426592fd255e4bb40bf971481eb03d4133821a81eb00146be40f1822a09d457a40e5800a0c3cb89882d01c9012602480e7869e062a070c0051fca099c8ff4083800a363a024c049001200140ed40498012062ca0980e1000a0bec07380f505420124a21835504ee344c08b88f91c3a020c1de952c8093038407a8049031603c411181f70c0d03d6073818b01c20bec0bb83c50012001440f82a5278e1d9c429889101e2510c1aa82771a260d5c08b80052eb205e4097826a81e3039c0c5800504461f547cd811681cf0384004818b0b9203c407340118022073a078c005002e4892073c18b054a38cc073835504be4df453d89ba81cf061c002831681cb593c8f440e180120384002830d03161b7ca3582230faa05e408b40e1800a0e840c540d587660f0a057c07104ed002617b80088153) (q (ReplayFast.packedGroup 6 0x58940ca400b8006062c0af835306660fac20f800b0d560a8416e828f056e20fcacf80c10d6a050c086810f2ace1bf42ee80da8017062c1a282a501da04f40054009868a0194af382bb0e3e010c41b81530c8207ca000c003000a0d4c03a833306fa0bc417e82ff003e0eac1cf82a3053e384c153800d0356226c430827904fe0914066800907c20004009886f2315004e0018013205a11ec8c240018006061400094b12319004e00182ff05fa0f841a9872505810026001841f001240cc12891a922ae42dc8a69191068203dc01c83e300ba103449340098006002481680ff20690026001841f045e004c07f91492162463c8aa869f0011004e001822f229e0614000919301ee00e41f1805d01290016001800500260054150808f1e1a092c23d9717069e062c15b82a1011e092c148828f039a01340ef9713000601340068f0d0602056c1e08125041218ec09380192efe158c2348a0c8033170412d84a3013601fa00ac013000a06ba009c013011e0a8404240138872004c002862326ce0a92009c34f000a004c0c5830b054a0d140ee9511285215742ab80152e72154409a81ac802b54440c5843527a2001c0b784da8027001400982a701cd004e06e834506a6002c00180dd058a0a9402581dd044e07cc1f5956700260aa49b7949c8027000c077400585e20bf417f82a3053e007c153800500063d247c581991f123e1c7bb8f6110d63dd2002c005002a11d40094015800611d48d94013800646a48ab84f9216d002e66082848013017407b83e30129001e9bf8be8800b000c8049035204240c44a8902c8007002400580070006025c18382a3014605dc002801300820082005c009000e000c04b83070546028c003800500f5002600c800b025a00d4a6e8acf0606001c00280090386005c0a8815d054a20bc1dd80510596205a004c019001604ac096803529ba0c0c0038003000a50940c382c5128200541508227008a2a1c2f08009086a191c06a40458016008401a801929ba2b3c1818005061e01062549420802b0a940028007284a2b3c00182c512820a44080805105960c3c543806f2df20152005c03500320c0c00394dd00d21b244269395000a3e6c0058041002a070c00b8005000e00d4a6e819a8083000c153871f056a08ac284844f0122019c46482872485005600280151f3500660038003060a007c15382a30032001c002881304c500d60038003060e0a8c00f82a700320cf40018007060e0c24151801f054e006401083ad02561d543f98719059a034c3448b42803f0e7c0c5400786a6011401a801f00060104003807300a6001405d40078006001c0688130800f011c0038003026101060228035011e0a94001804902560c2c0208155068a04f40c5806b26fe0aec3e38e0d01c60a12024c035011e0a942ae805900820d143bc40458092011401a801f000601dc036805381a2014a036c0051e1a03d452b952d09da032c1db806c80ef00140e6804500921574002834527a10166001805390360c2a024c045006a007c152808f008e000c068830b054a023c002815b029e041c092882f005a026c4bf4047800a3c34125847b01e9011601a801f008a011c001812b07dd011e0018201013e028462382090615011615280050146023c042403587aa062c01a804508421524acf8284808b0bf401a80a30666007c17f814b000a0a8c7a38177278e21349ca83d503160a9c14f952d0156099c02980a3000a0d14a03403586a60f540c5829f068a0ccc1be800d075a00dc17e80050546007c1ea818b054e0a7c7a382ff04de4f1c4269395006a0d149bf8005086d00de6608044803f00dc40d815b029e0bf41a7818b03a60a9431d82b9003e078201bc0210666000c00280590146034401b817726e20d141a9834f06162134006818b02460cf41be82a307264e54a7f82a7053e011c44d8897009202aa02cc00500b20cf421c40499106012201ec34f06a60df41d683ab0079016602c8353188e098cab380c480b30d3c0c5834500060c2c14f8cc103c1006614f801880ab000c1838305054a00140c382c50e3e0adc15c82910526077ca61823f0d0e049431d84110cf5005600a818a806b001401a4053800a1c3c8ff8e2f207d0126b2783b50e320b2ca10805300aa084cade8081173205ec59a40458a4e15242a18545059e0f3201ec0210666149c2a485430132175c2558063008900d62aa8f0d1c5e092a00cc005079e012406b81ca802b0014a1282230069002e002827304ea072a004c6f72df20462001c009069e0024001801900e6028c00282c50446509491287d503b2045a004c003003201cc00480a3000a062c00682a70542016417982f5002a02b400593f1049d005600c80590006001403982f32852062c00a93f100ee0894119813e802b000c00c80a300b20bd4137823d10aa209441c807305e60014a889429001212341a282a1035a1f2cb9c96d101c2589401e807c8017001400a806d1e1a295c2aa84ef007a239c338884d10aa4e5441c8e2d0512002c2ac405980320a840c5800300e6002405180050ba205cc17d8059057a022422797d30509022603980a3047255b202cc005284a17440ec878507ae1f2cb9c96d1150d006600c834f0012006400286050746504c00180a3000a087408b4035a44a1f5200cc0090006028c002818b0112) (ReplayFast.packedGroup 6 0x83c5888755038a046c009813910fe021c0dc9725060a00c437d80151116589408884cb0052012402685150d050056352801480730c2c3278038809b036406e404b93120372024c71f01b9000e00183e0808f074c06e4045911e0372021c003017901060018bce807f1e1406e40398006320a01bc2a70fa900d647480dc80635d9c06e402dab3e0372015c00322b900a615a80dc8047000c8b44021800609ea00fc28f01b9006612b80dc802f000c061400b8026006400f800b0386005c18c400b8006007c0c58001003202dc0058989001a004c0ed854928d60c14186864f002a00a42a885e1004206b40cf88cf2166217c09b84ab0d29008600c80b7000251ac0c5800b0026076c182864f002a00a42a882d50a92149c152871f03460b7438c80250055007e0c580190116002a00cc01900260004049800b0316371c00f82ad0042008c15080291b960004009800b0032062c00f802305420ab443f8093004200a449096f9007e0c143698087011a1e540cf842f1792191c6c283471a1e04ca014c00d003a27143c58385040a27ea011c003055a0c14152871f05221ad402f811108be1122010c003055a0c141d880c322ea005439681110e321ad40118005814a001200fc019087100760068859150d0066001801307d60004049800b0316371c00c82ad083e00fc43f83050c461b4c62380030316003438f800902fa1e2c4318c4506fe09b45464019800600040c5800b1b8e003400983eb012605cca128019054215c400e8719055e0cdc17d862312821a14b3d401d8ae2062c7cd82bd01124e6c3154019800600040b98125025a50940c58dc70026024c38f82a51f3607c400482910e322a1c31d867b055e1044343400b8016000c00087e322d1002e0018001002608d40ed9169001615c422d915e8017000c0009167031608d40e58013054a1c7c81181a3226200c4005401380060a7c1518013049a0eb405b8001017e0234043818b1b8e006417b83030cf21e2406782af031e1c64010801f003a10bc58581e88043000c05b80cf010e19e40928c09001a1c6419a8159011a02dc20f85ff27521f0412e85d3034e128c05c40198002004c05b818b1b8e00340438393053e0a8c12683ad017e0df401f86df05f2006458881492972060419a863526fe13ec3ee806307a2226448080b70816064c164829b0ebe1e3200cc0bf00320034131833b0491007e20f8082803300fc05b8dc7010e079c11286630f620d2a009c3ad0002004c14683030271004e0008013060600641be800d06220eac2a4806307a22264480889f11e60e4c10e8007800e1c6200cc00102e5004e0c580130a920eac1c980011312007c0ae812d02a21f64010801904ae18ec0c788470a0616a49b4832a8033062c14f801880433e6c2c885ca80330df46608018803f00042a4852706120b5410e80a880331524006862b006d004e00183ab00020abc38c8f9b086e4dfc11c821c801f000c9c0400983160a3c1bc87cb01690016001917b08c245c2000c00102d60d3c0048353000a000419980190dbe003c2b98527001a1c6409e85432c6a0182007c00300320c040098353000a00040ea8073003e003c8c5401f800611b4238918680330d4c04e800480270d4c1d58004801f000c23591ae800b00140048001068a058c38c803d0a92062c29380130542003a009c2a7054a3d1c147802b0025002600180051e1a0004004807308da5c5a004c085000b00040c58005068a4dfc413871e800b0d4c0008345053e0eb41be818b001a0ccc01b40018006000401080eb00020d3c002800902a605941a9818b02be0d14046808703a600b4079801f054206240148035148a00640a195670b9500d60c582bb27761904543956703f900a600183b10826030c1e181c12905007e000834f000a054c0b2818b0012074c0468087005a0d4c0af82a501820a4c14782b7107e042c0868015150e559c37e85dd03f9005600183b108260652004c34f001203340f0400980060d3c043808d05fe05940c5815f068a4dfc15d93bb107e063cacf87c504860d0a002c00505fa0004004881b00063e0c8d382a5205a023c01891390017016c0c54009800a000440d800b05fa0a940c5808f05220adc004863b032202ca005c00b2ace10dcbe684930871002eab382fd054a062c004c00306020bf4147835302561c645438d92800b073400482a100020d1400282628013062c00083530e320d140048f47054e0034152871f051e0a4400580130056277c297975c8027000c1d8830f00ae44ca005c0032ace0894543857b07d6013a004c00106a61c64006834506660df41d6829f072606ac44f889911e62404002800780c60b84145894917c627a40fa4005831654440b782250982001c21b4001869e000c002800100120d4c0af818b02ca002c56780130d560a8414782b7107e00a4094801f05ea005401a845f02161ad201acbf7026d00a6001918910c6469c01490b4803f043435a401380062b3c0068353068a01d419982a5148a02c402180190026559c03182b11136227c43088f3106609fc00f82f50bc200540db82c3018e03a42ed85df0ca2080c0f5858d1291007eab38d730339006609e828480272914567801305ea00540a1892303122e3a00ac00301860f0c8a880fd2961004e0018a45159e0c2c31282eb0286))) (q (ReplayFast.packedGroup 4 0xb54005812d024a00240ed80a3284a0014014801f008a222c6898225008600940ba833b18a500160038003060e0004005812d0012076c03880a3001e32ac002803f0fa22a92002c007054a0004001807100360c9c00c801d028e001400b400f889223e4021400b80660c32004c0010006028c015846d0045001e15180010146003a001c34f0002009c1a9800104ee06e400380030012000406880a3029e056c092812d02c600d4023867b0c76103c04d87f100860d0a004c0070006206c120400785fa000e0008123000600ec0004003801a0ccc001854900c60ac444d8861000210840dc802d01a2028c00380390685001e0008421005a034419980a30c9600f4010802f0685000e00080d10146000c13b8177001a0ccc1a295112852001c18581370016082c11282b111362184009800905de03cc00a85db0956300a00ac3c32906005a009c64b048a0084145400b89ca002441e4007868a000406880a300060034199864b06fa0e4c14f83ad0356226c44f889910c223cc48080a7048a13940108225000d0006009812b00260004005839f055900060058001022e0e8c0d0821c8027000400980c90015004e00581a50002088ca35978b022e00dc7cd400b802a002c2a680010eaa1b7c0098149055a0bec03c877b02f10056005854d0002) (q (ReplayFast.packedGroup 2 0x26002839f0006088c1ee8007025a1214912936f1a25001e0018001015e00141cf80030002088c1d083dd0f7e037a002c001004e001c0018001012e0c1c005812d024a002403880a30372012c0028421024205740a8864f008e010431d867b00321122002c00303720004038825f015e00340038097060e) (ReplayFast.packedGroup 1 0x3000a03240008097000600040578007024a001411193e328920e9c0d0839f0146002409080410021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38130 : (runProg 6 (evenMask 217) (s38130,get4 s38130 0) p38130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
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
  intro h38 h40 h76 h82 h84 h86 h88 h90 h100 h104 h106 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3298 127),Z6880,(R u1 Z3 1)⟩,⟨(R u79 Z752 79),Z4366,Z7361,(R u79 Z752 79)⟩,⟨(R Z1787 u36 36),Z5495,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2536 113),(R Z6215 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3572,Z7006,(R (R Z167 u12 12) u36 36)⟩,⟨Z1023,Z4688,(R Z7658 u118 118),Z1023⟩,⟨(R u40 Z1978 40),Z5740,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2745 113),Z6478,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,Z7136,(R u65 Z434 65)⟩,⟨(R u90 Z1330 90),Z4858,(R Z7764 u118 118),(R u90 Z1330 90)⟩,⟨Z2197,Z5907,Z2197,Z2197⟩,⟨Z3018,Z6627,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),Z4032,(R Z7249 u82 82),(R u79 Z645 79)⟩,⟨Z1504,Z5180,Z1504,Z1504⟩,⟨Z2355,Z6070,Z2355,Z2355⟩,⟨Z3194,(R Z6758 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3351,(R Z6904 u82 82),(R u65 Z27 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4470,Z7423,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1852 100),Z5628,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2570 113),Z6250,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R Z7032 u118 118),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4726,Z7684,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2039 40),Z5825,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z2846 127),Z6534,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3829,(R Z7165 u118 118),(R (R Z485 u12 12) u26 26)⟩,⟨Z1370,Z4892,Z7803,Z1370⟩,⟨Z2238,Z5980,Z2238,Z2238⟩,⟨Z3074,Z6679,Z3074,Z3074⟩⟩,⟨⟨Z689,Z4146,(R Z7280 u82 82),Z689⟩,⟨(R u90 Z1538 90),(R Z5244 u84 84),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2384,Z6100,Z2384,Z2384⟩,⟨(R Z3225 u118 118),Z6782,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z6927,(R u1 Z45 1)⟩,⟨(R Z888 u26 26),Z4530,Z7485,(R Z888 u26 26)⟩,⟨(R u38 Z1881 38),Z5659,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u113 Z2633 113),Z6282,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3696,Z7062,(R u86 Z287 86)⟩,⟨Z1167,(R (R Z4777 u84 84) u106 106),(R Z7710 u118 118),Z1167⟩,⟨Z2121,(R Z5842 u106 106),Z2121,Z2121⟩,⟨(R u49 Z2917 49),Z6559,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3866,(R Z7187 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5071 u84 84),(R Z7835 u118 118),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u100 Z2276 100),Z6007,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3109,(R Z6710 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z711,(R Z4204 u84 84),Z7299,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5286 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6151,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z6825,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,(R Z6980 u118 118),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),Z4648,(R Z7632 u118 118),(R Z967 u84 84)⟩,⟨(R u38 Z1930 38),Z5704,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u100 Z2681 100),Z6412,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3733,Z7117,(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),Z4834,Z7742,(R Z1260 u26 26)⟩,⟨Z2145,Z5859,Z2145,Z2145⟩,⟨Z2966,(R Z6595 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z606 76),(R Z3947 u106 106),(R Z7232 u82 82),(R u76 Z606 76)⟩,⟨Z1464,Z5145,(R Z7852 u118 118),Z1464⟩,⟨Z2329,(R Z6034 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z6731 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4248 u84 84),Z7339,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5308 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6184 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z6844,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R Z6884 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4438,Z7383,(R u79 Z757 79)⟩,⟨(R u100 Z1797 100),Z5507,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2541,(R Z6223 u82 82),Z2541,Z2541⟩⟩,⟨⟨(R u76 Z178 76),Z3585,Z7012,(R u76 Z178 76)⟩,⟨(R Z1045 u22 22),Z4700,(R Z7665 u118 118),(R Z1045 u22 22)⟩,⟨Z2015,Z5749,Z2015,Z2015⟩,⟨(R u38 Z2767 38),Z6492,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3794,Z7144,(R u65 Z446 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4879,(R Z7768 u118 118),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2212,Z5939,Z2212,Z2212⟩,⟨(R u63 Z3037 63),Z6656,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4040,(R Z7254 u82 82),(R u79 Z656 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5187,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u38 Z2359 38),Z6083,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3198,(R (R Z6762 u82 82) u118 118),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3366,(R Z6908 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z794 79),Z4492,Z7434,(R u79 Z794 79)⟩,⟨(R u100 Z1859 100),(R Z5635 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2595 49),Z6256,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,(R Z7037 u82 82),(R u65 Z233 65)⟩,⟨Z1141,Z4756,Z7688,Z1141⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5830,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 Z2852 127),Z6539,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z496 76),Z3843,(R Z7170 u118 118),(R u76 Z496 76)⟩,⟨Z1388,Z4898,Z7807,Z1388⟩,⟨Z2243,Z5987,Z2243,Z2243⟩,⟨Z3087,Z6686,Z3087,Z3087⟩⟩,⟨⟨Z693,(R Z4162 u106 106),(R (R Z7285 u82 82) u118 118),Z693⟩,⟨Z1542,(R Z5254 u84 84),Z1542,Z1542⟩,⟨(R Z2397 u106 106),Z6110,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3229 u118 118),Z6790,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,Z6935,(R u65 Z66 65)⟩,⟨Z923,Z4542,Z7589,Z923⟩,⟨Z1913,Z5683,Z1913,Z1913⟩,⟨Z2645,Z6290,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z308 15),Z3704,(R Z7066 u118 118),(R u15 Z308 15)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4781 u84 84),Z7720,(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2131 u106 106),(R Z5847 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2930 49),(R Z6564 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3875,(R Z7197 u82 82),(R u79 Z556 79)⟩,⟨(R u76 Z1426 76),(R Z5120 u106 106),Z7839,(R u76 Z1426 76)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6015,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3114,(R Z6714 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z716,(R Z4211 u84 84),(R Z7305 u118 118),Z716⟩,⟨Z1619,(R (R Z5292 u84 84) u106 106),Z1619,Z1619⟩,⟨Z2492,Z6159,Z2492,Z2492⟩,⟨(R u127 Z3253 127),Z6829,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,Z6989,(R u65 Z126 65)⟩,⟨Z974,(R Z4658 u106 106),Z7640,Z974⟩,⟨(R u38 Z1934 38),Z5726,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u100 Z2690 100),Z6438,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z374 u24 24),Z3741,Z7122,(R Z374 u24 24)⟩,⟨(R u90 Z1267 90),(R Z4842 u106 106),(R Z7746 u118 118),(R u90 Z1267 90)⟩,⟨Z2149,Z5863,Z2149,Z2149⟩,⟨(R Z2987 u26 26),Z6608,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u76 Z610 76),(R Z3982 u84 84),(R (R Z7236 u82 82) u118 118),(R u76 Z610 76)⟩,⟨Z1482,Z5168,Z1482,Z1482⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z6742,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4318,Z7343,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5312 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6191 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),Z6859,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,Z6891,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4450,Z7391,(R u15 Z762 15)⟩,⟨(R u100 Z1801 100),Z5595,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2545 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3602,Z7024,Z194⟩,⟨(R u86 Z1052 86),Z4712,(R Z7676 u118 118),(R u86 Z1052 86)⟩,⟨(R Z2025 u104 104),(R Z5817 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),Z6503,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3810,Z7151,(R u65 Z452 65)⟩,⟨Z1343,(R Z4883 u106 106),Z7783,Z1343⟩,⟨Z2219,Z5956,Z2219,Z2219⟩,⟨(R u127 Z3051 127),(R Z6666 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4122 u84 84),(R (R Z7263 u82 82) u118 118),(R u79 Z660 79)⟩,⟨Z1530,Z5192,Z1530,Z1530⟩,⟨(R u38 Z2363 38),Z6090,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3209,Z6768,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R Z6914 u82 82),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4502,Z7443,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5639,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2609 49),Z6264,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z247,Z3644,(R Z7048 u82 82),Z247⟩,⟨(R Z1153 u24 24),Z4764,Z7693,(R Z1153 u24 24)⟩,⟨Z2084,Z5834,Z2084,Z2084⟩,⟨(R u40 Z2871 40),Z6548,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z512,Z3854,(R Z7176 u82 82),Z512⟩,⟨Z1393,Z4902,Z7812,Z1393⟩,⟨(R Z2263 u36 36),Z5992,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3093,(R Z6695 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z697,Z4174,(R Z7289 u82 82),Z697⟩,⟨(R u86 Z1546 86),(R (R Z5261 u84 84) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2401,Z6132,Z2401,Z2401⟩,⟨(R u63 Z3235 63),Z6815,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z6970,Z88⟩,⟨Z936,(R Z4624 u106 106),Z7596,Z936⟩,⟨(R Z1920 u102 102),(R Z5690 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2665,Z6312,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z328 79),Z3718,Z7081,(R u79 Z328 79)⟩,⟨(R u88 Z1228 88),(R Z4806 u106 106),Z7727,(R u88 Z1228 88)⟩,⟨Z2137,(R Z5851 u106 106),Z2137,Z2137⟩,⟨(R u113 Z2946 113),Z6571,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z595 76),Z3880,(R Z7216 u82 82),(R u76 Z595 76)⟩,⟨(R u90 Z1433 90),Z5130,(R Z7844 u118 118),(R u90 Z1433 90)⟩,⟨Z2300,(R Z6023 u118 118),Z2300,Z2300⟩,⟨Z3119,Z6720,Z3119,Z3119⟩⟩,⟨⟨Z720,(R (R Z4228 u84 84) u106 106),Z7322,Z720⟩,⟨(R Z1630 u24 24),(R (R Z5297 u84 84) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2502 u104 104),Z6166,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3257 127),Z6835,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,Z6995,(R u65 Z130 65)⟩,⟨Z984,(R Z4668 u106 106),Z7646,Z984⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5731,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u49 Z2707 49),Z6448,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3760,(R Z7126 u118 118),(R Z401 u104 104)⟩,⟨(R u90 Z1315 90),Z4847,Z7756,(R u90 Z1315 90)⟩,⟨Z2153,Z5870,Z2153,Z2153⟩,⟨(R Z2991 u26 26),Z6615,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 Z614 76),Z4004,(R Z7240 u82 82),(R u76 Z614 76)⟩,⟨Z1493,(R Z5172 u106 106),Z1493,Z1493⟩,⟨Z2347,Z6056,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6747,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4342 u106 106),Z7350,(R u79 Z744 79)⟩,⟨Z1712,(R Z5457 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2528 113),(R Z6196 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),Z6870,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z6898,(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4458,Z7396,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1817,Z5604,Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z6242,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3615,Z7028,(R u1 Z211 1)⟩,⟨(R u86 Z1059 86),Z4719,(R Z7680 u118 118),(R u86 Z1059 86)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5821 u106 106),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u127 Z2834 127),Z6515,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z481 u12 12),Z3816,(R Z7161 u118 118),(R Z481 u12 12)⟩,⟨Z1356,(R Z4887 u106 106),Z7793,Z1356⟩,⟨Z2230,Z5966,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6671,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z682,Z4132,(R Z7269 u82 82),Z682⟩,⟨(R u86 Z1534 86),(R Z5235 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2367,(R Z6095 u118 118),Z2367,Z2367⟩,⟨Z3216,Z6775,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,Z6919,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4512,Z7450,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5649,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2622 113),Z6275,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3651,(R Z7052 u82 82),(R u86 Z276 86)⟩,⟨(R u88 Z1159 88),(R Z4771 u84 84),Z7701,(R u88 Z1159 88)⟩,⟨Z2105,(R Z5838 u106 106),Z2105,Z2105⟩,⟨(R u88 Z2903 88),Z6552,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z536 u12 12),Z3861,(R Z7183 u82 82),(R Z536 u12 12)⟩,⟨Z1403,(R Z5062 u84 84),Z7816,Z1403⟩,⟨(R (R Z2268 u12 12) u36 36),Z5998,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3097,(R Z6703 u118 118),Z3097,Z3097⟩⟩,⟨⟨Z706,Z4182,Z7294,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5265 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6140,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z6819,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,Z6976,(R u1 Z92 1)⟩,⟨Z961,Z4636,Z7626,Z961⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5694,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R Z2672 u36 36),(R Z6342 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3726,Z7112,(R u79 Z340 79)⟩,⟨Z1248,Z4826,Z7733,Z1248⟩,⟨Z2141,Z5855,Z2141,Z2141⟩,⟨(R u113 Z2955 113),Z6584,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z602 76),Z3886,(R Z7226 u82 82),(R u76 Z602 76)⟩,⟨Z1452,Z5135,(R Z7848 u118 118),Z1452⟩,⟨Z2321,Z6028,Z2321,Z2321⟩,⟨Z3123,Z6726,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z726 15),(R Z4238 u84 84),Z7331,(R u15 Z726 15)⟩,⟨(R u88 Z1649 88),(R Z5301 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2509 49),(R Z6172 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z6839,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3557,(R Z6999 u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z991 u24 24),Z4678,(R Z7650 u118 118),(R Z991 u24 24)⟩,⟨(R u38 Z1942 38),(R Z5736 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2738 113),Z6460,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3765,Z7132,(R u1 Z415 1)⟩,⟨(R u90 Z1321 90),Z4853,Z7760,(R u90 Z1321 90)⟩,⟨Z2157,Z5883,Z2157,Z2157⟩,⟨(R u90 Z3004 90),Z6620,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z618,Z4020,(R Z7245 u82 82),Z618⟩,⟨Z1497,(R Z5176 u106 106),Z1497,Z1497⟩,⟨Z2351,Z6064,Z2351,Z2351⟩,⟨Z3186,(R Z6752 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z748 79),Z4356,Z7356,(R u79 Z748 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5484,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2532 113),(R Z6204 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),(R Z6876 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3299 127),(R Z6881 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4368,(R Z7368 u118 118),(R u79 Z753 79)⟩,⟨(R Z1788 u36 36),Z5499,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2537 113),(R Z6219 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3575,(R Z7007 u118 118),(R u76 Z172 76)⟩,⟨Z1037,Z4690,Z7659,Z1037⟩,⟨(R u40 Z1983 40),Z5743,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2750 u118 118),(R Z6486 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3774,Z7139,(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),(R Z4876 u106 106),Z7765,(R u90 Z1333 90)⟩,⟨Z2203,Z5911,Z2203,Z2203⟩,⟨(R u63 Z3024 63),Z6628,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4034,(R Z7251 u82 82),(R u79 Z646 79)⟩,⟨Z1510,Z5181,Z1510,Z1510⟩,⟨(R u38 Z2356 38),Z6072,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3195,(R Z6759 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,(R Z6905 u82 82),(R u65 Z28 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4482,Z7424,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1853 100),Z5630,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2575 113),Z6251,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R Z7034 u118 118),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4728,(R Z7685 u118 118),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 Z2040 40),Z5826,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z2847 127),Z6535,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z486 76),Z3830,Z7166,(R u76 Z486 76)⟩,⟨Z1375,Z4893,Z7804,Z1375⟩,⟨Z2240,Z5982,Z2240,Z2240⟩,⟨Z3080,(R Z6682 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z690,Z4147,(R (R Z7281 u82 82) u118 118),Z690⟩,⟨(R u90 Z1539 90),(R Z5246 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2390,(R Z6103 u82 82),Z2390,Z2390⟩,⟨Z3226,Z6783,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,Z6929,(R u65 Z62 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4534,(R Z7486 u118 118),(R (R Z889 u22 22) u26 26)⟩,⟨Z1887,Z5660,Z1887,Z1887⟩,⟨(R u113 Z2634 113),Z6283,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3697,Z7063,(R u86 Z290 86)⟩,⟨Z1181,(R Z4778 u84 84),Z7711,Z1181⟩,⟨Z2122,(R Z5843 u106 106),Z2122,Z2122⟩,⟨(R u49 Z2920 49),Z6560,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,(R Z7190 u82 82),(R u79 Z550 79)⟩,⟨(R u90 Z1421 90),(R Z5072 u84 84),Z7836,(R u90 Z1421 90)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6008,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3111,(R Z6711 u118 118),Z3111,Z3111⟩⟩,⟨⟨Z712,(R Z4206 u84 84),Z7301,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5288 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,Z6154,Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z6826,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,Z6981,(R u65 Z116 65)⟩,⟨Z969,(R Z4652 u106 106),Z7633,Z969⟩,⟨(R u38 Z1931 38),Z5706,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2684,Z6414,Z2684,Z2684⟩⟩,⟨⟨Z349,Z3735,Z7118,Z349⟩,⟨(R u90 Z1262 90),Z4836,Z7743,(R u90 Z1262 90)⟩,⟨Z2146,Z5860,Z2146,Z2146⟩,⟨Z2968,(R Z6596 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z607 76),Z3959,(R Z7233 u82 82),(R u76 Z607 76)⟩,⟨Z1465,Z5146,Z1465,Z1465⟩,⟨Z2330,(R Z6035 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6732,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4250 u84 84),Z7340,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5309 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6186 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z6845,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,Z6885,(R u1 Z12 1)⟩,⟨Z758,Z4440,Z7387,Z758⟩,⟨(R u100 Z1798 100),Z5587,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2542 49),(R (R Z6225 u82 82) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3589,Z7013,(R u100 Z180 100)⟩,⟨(R Z1046 u22 22),Z4706,Z7666,(R Z1046 u22 22)⟩,⟨Z2016,Z5750,Z2016,Z2016⟩,⟨(R Z2775 u22 22),Z6494,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z447 65),Z3797,Z7147,(R u65 Z447 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4880,Z7770,(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2215,(R Z5947 u118 118),Z2215,Z2215⟩,⟨(R u127 Z3045 127),Z6659,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4042,(R (R Z7255 u82 82) u118 118),(R u79 Z657 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5188,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2360,Z6084,Z2360,Z2360⟩,⟨Z3199,(R Z6763 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R Z6909 u82 82),(R u65 Z32 65)⟩,⟨Z811,Z4496,Z7439,Z811⟩,⟨(R u100 Z1860 100),(R Z5636 u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2596 49),Z6258,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R Z7042 u82 82),(R u65 Z237 65)⟩,⟨Z1142,Z4757,Z7689,Z1142⟩,⟨(R u40 Z2050 40),Z5831,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2855,Z6540,Z2855,Z2855⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3847,Z7171,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1389,Z4899,Z7808,Z1389⟩,⟨Z2245,Z5988,Z2245,Z2245⟩,⟨Z3089,Z6687,Z3089,Z3089⟩⟩,⟨⟨Z694,(R Z4164 u106 106),(R Z7286 u82 82),Z694⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5255 u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2398 u102 102),Z6124,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3232 63),Z6807,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,Z6941,(R u65 Z68 65)⟩,⟨Z926,Z4544,Z7592,Z926⟩,⟨Z1917,Z5684,Z1917,Z1917⟩,⟨Z2647,Z6291,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z314 15),Z3706,Z7067,(R u15 Z314 15)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4782 u84 84),Z7722,(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2133 u106 106),(R Z5848 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),Z6566,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3876,(R Z7199 u82 82),(R u79 Z557 79)⟩,⟨Z1427,Z5123,Z7841,Z1427⟩,⟨(R u76 Z2287 76),Z6016,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3115,Z6715,Z3115,Z3115⟩⟩,⟨⟨Z717,(R Z4212 u84 84),Z7306,Z717⟩,⟨(R Z1627 u24 24),(R (R Z5294 u84 84) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2493,(R Z6162 u118 118),Z2493,Z2493⟩,⟨(R u127 Z3254 127),Z6831,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,(R Z6990 u118 118),(R u65 Z127 65)⟩,⟨Z978,(R Z4660 u106 106),(R Z7641 u118 118),Z978⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5728,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R Z2695 u84 84),(R Z6442 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u88 Z382 88),Z3756,Z7123,(R u88 Z382 88)⟩,⟨(R u90 Z1268 90),Z4843,Z7747,(R u90 Z1268 90)⟩,⟨Z2150,Z5864,Z2150,Z2150⟩,⟨(R Z2988 u26 26),Z6610,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u76 Z611 76),Z3990,(R Z7237 u82 82),(R u76 Z611 76)⟩,⟨Z1490,Z5169,Z1490,Z1490⟩,⟨Z2343,Z6042,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z6743,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4322,Z7344,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6192 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),Z6860,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z6893,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4452,Z7392,(R u15 Z766 15)⟩,⟨Z1808,Z5600,Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R Z6231 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3604,(R Z7025 u118 118),(R u1 Z199 1)⟩,⟨(R u86 Z1053 86),Z4714,Z7677,(R u86 Z1053 86)⟩,⟨(R Z2027 u104 104),(R Z5818 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),Z6510,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z455,Z3811,Z7158,Z455⟩,⟨Z1349,(R Z4884 u106 106),Z7786,Z1349⟩,⟨Z2223,(R Z5962 u82 82),Z2223,Z2223⟩,⟨(R u127 Z3056 127),(R Z6667 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,(R Z4123 u84 84),(R Z7264 u82 82),Z669⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5211 u84 84),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2364,Z6091,Z2364,Z2364⟩,⟨Z3210,Z6769,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,(R (R Z6915 u82 82) u118 118),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4506,Z7445,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5643,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2610 49),Z6270,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z249,Z3645,(R Z7049 u82 82),Z249⟩,⟨(R Z1154 u24 24),Z4765,Z7694,(R Z1154 u24 24)⟩,⟨Z2086,Z5835,Z2086,Z2086⟩,⟨(R u40 Z2876 40),Z6549,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u15 Z529 15),Z3858,(R Z7177 u82 82),(R u15 Z529 15)⟩,⟨Z1394,Z4903,(R Z7813 u118 118),Z1394⟩,⟨(R (R Z2264 u12 12) u36 36),Z5994,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3094,(R Z6696 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z702,Z4176,(R (R Z7290 u82 82) u118 118),Z702⟩,⟨Z1553,(R Z5262 u84 84),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6816 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,Z6972,(R u1 Z89 1)⟩,⟨Z940,Z4628,Z7604,Z940⟩,⟨(R Z1922 u102 102),(R Z5691 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2668 u36 36),Z6316,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z331 79),Z3719,Z7106,(R u79 Z331 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4809,(R Z7728 u118 118),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2138,(R Z5852 u106 106),Z2138,Z2138⟩,⟨(R u113 Z2947 113),Z6572,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z599 76),Z3881,(R Z7217 u82 82),(R u76 Z599 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5131 u106 106),Z7845,(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2316,(R Z6024 u118 118),Z2316,Z2316⟩,⟨Z3120,Z6721,Z3120,Z3120⟩⟩,⟨⟨Z721,(R Z4232 u84 84),Z7324,Z721⟩,⟨(R Z1631 u24 24),(R Z5298 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2503,Z6167,Z2503,Z2503⟩,⟨(R u127 Z3258 127),Z6836,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z139,Z3540,Z6996,Z139⟩,⟨Z985,(R Z4670 u106 106),Z7647,Z985⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5732 u106 106),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u49 Z2713 49),Z6454,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z406,Z3762,Z7127,Z406⟩,⟨(R u90 Z1317 90),Z4848,(R Z7757 u118 118),(R u90 Z1317 90)⟩,⟨Z2154,Z5871,Z2154,Z2154⟩,⟨Z2992,Z6616,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z615 76),Z4006,(R Z7242 u82 82),(R u76 Z615 76)⟩,⟨Z1494,(R Z5173 u106 106),Z1494,Z1494⟩,⟨Z2348,Z6059,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R Z6748 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4344 u106 106),(R Z7351 u118 118),(R u79 Z745 79)⟩,⟨(R u38 Z1729 38),Z5459,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2529 113),(R Z6200 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),Z6871,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R Z6899 u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4462,(R Z7397 u118 118),(R u79 Z786 79)⟩,⟨(R u100 Z1846 100),Z5606,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2550 49),Z6244,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3616,(R Z7029 u118 118),(R u1 Z213 1)⟩,⟨Z1063,Z4720,Z7681,Z1063⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5822 u106 106),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u127 Z2837 127),Z6519,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3817,Z7162,(R (R Z482 u12 12) u26 26)⟩,⟨Z1364,(R Z4888 u106 106),(R Z7794 u118 118),Z1364⟩,⟨Z2231,Z5968,Z2231,Z2231⟩,⟨(R u127 Z3063 127),Z6672,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z683,Z4138,(R (R Z7270 u82 82) u118 118),Z683⟩,⟨(R u86 Z1535 86),(R Z5236 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u38 Z2368 38),(R Z6096 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3219,Z6776,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,Z6920,(R u1 Z41 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4522,(R Z7451 u118 118),(R (R Z885 u22 22) u26 26)⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨(R u113 Z2623 113),Z6276,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3690,Z7057,(R u86 Z281 86)⟩,⟨(R u88 Z1161 88),(R Z4772 u84 84),Z7702,(R u88 Z1161 88)⟩,⟨Z2107,(R Z5839 u106 106),Z2107,Z2107⟩,⟨(R (R Z2906 u104 104) u118 118),Z6554,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3862,(R Z7184 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1412,(R (R Z5066 u84 84) u106 106),(R Z7817 u118 118),Z1412⟩,⟨(R u100 Z2273 100),Z5999,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3099,(R Z6704 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z707,Z4186,Z7295,Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5266 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6146,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),Z6821,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,Z6977,(R u1 Z102 1)⟩,⟨(R Z964 u84 84),Z4638,Z7629,(R Z964 u84 84)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5700,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R Z2673 u36 36),Z6402,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3729,Z7113,(R u79 Z341 79)⟩,⟨(R Z1256 u26 26),Z4827,Z7736,(R Z1256 u26 26)⟩,⟨Z2142,Z5856,Z2142,Z2142⟩,⟨(R u113 Z2956 113),Z6588,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z603 76),Z3915,(R Z7227 u82 82),(R u76 Z603 76)⟩,⟨Z1454,Z5136,(R Z7849 u118 118),Z1454⟩,⟨Z2326,Z6030,Z2326,Z2326⟩,⟨Z3124,Z6727,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z727 15),(R Z4240 u84 84),Z7332,(R u15 Z727 15)⟩,⟨(R u88 Z1650 88),(R Z5303 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2510 49),(R Z6174 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),Z6840,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3559,Z7000,(R Z164 u36 36)⟩,⟨(R Z992 u24 24),Z4680,Z7651,(R Z992 u24 24)⟩,⟨(R u38 Z1943 38),(R Z5737 u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2739 113),Z6472,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3767,Z7133,(R u1 Z420 1)⟩,⟨(R u90 Z1324 90),Z4855,(R Z7761 u118 118),(R u90 Z1324 90)⟩,⟨Z2162,Z5891,Z2162,Z2162⟩,⟨(R u90 Z3006 90),(R Z6622 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4024 u106 106),(R (R Z7246 u82 82) u118 118),(R u15 Z621 15)⟩,⟨Z1499,(R Z5177 u106 106),Z1499,Z1499⟩,⟨Z2352,Z6066,Z2352,Z2352⟩,⟨Z3188,(R Z6753 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z749 79),Z4358,Z7357,(R u79 Z749 79)⟩,⟨Z1765,Z5487,Z1765,Z1765⟩,⟨(R u113 Z2533 113),(R Z6211 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),Z6877,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3300 127),Z6882,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z4422,Z7371,(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),Z5503,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2538 113),(R Z6220 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3577,Z7010,(R u100 Z174 100)⟩,⟨Z1038,Z4692,Z7662,Z1038⟩,⟨Z1989,Z5747,Z1989,Z1989⟩,⟨Z2755,(R Z6488 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z440 65),Z3792,Z7140,(R u65 Z440 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4877,(R Z7766 u118 118),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2204,Z5915,Z2204,Z2204⟩,⟨(R u63 Z3025 63),Z6654,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4036,(R Z7252 u82 82),(R u79 Z647 79)⟩,⟨Z1516,Z5183,Z1516,Z1516⟩,⟨(R u38 Z2357 38),Z6080,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3196,(R Z6760 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R Z6906 u82 82),(R u65 Z29 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4484,Z7429,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u100 Z1854 100),Z5631,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6254,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,Z7035,(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z4730,Z7686,(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5827,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u127 Z2849 127),Z6536,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3832,Z7167,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1376,Z4894,Z7805,Z1376⟩,⟨Z2241,Z5984,Z2241,Z2241⟩,⟨Z3085,(R Z6683 u118 118),Z3085,Z3085⟩⟩,⟨⟨Z691,Z4158,(R Z7282 u82 82),Z691⟩,⟨(R u86 Z1540 86),(R Z5247 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6106,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3227 u118 118),Z6788,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R Z6930 u118 118),(R u65 Z63 65)⟩,⟨Z917,Z4538,Z7573,Z917⟩,⟨Z1911,Z5661,Z1911,Z1911⟩,⟨(R u113 Z2635 113),(R Z6286 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3699,Z7064,(R Z295 u102 102)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4779 u84 84),Z7718,(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2128,(R Z5844 u106 106),Z2128,Z2128⟩,⟨(R u49 Z2921 49),(R Z6562 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3873,(R Z7191 u82 82),(R u79 Z551 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5091,Z7837,(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2278 76),Z6011,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3112,(R Z6712 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z713,(R Z4208 u84 84),Z7303,Z713⟩,⟨Z1606,(R Z5289 u84 84),Z1606,Z1606⟩,⟨(R u40 Z2465 40),Z6155,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3251 127),(R Z6827 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3514,Z6983,(R u65 Z117 65)⟩,⟨Z972,(R Z4654 u106 106),Z7638,Z972⟩,⟨(R u38 Z1932 38),Z5707,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u100 Z2685 100),Z6416,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z353,Z3737,Z7119,Z353⟩,⟨(R u90 Z1264 90),Z4838,Z7744,(R u90 Z1264 90)⟩,⟨Z2147,Z5861,Z2147,Z2147⟩,⟨Z2976,Z6599,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z608 76),Z3978,(R Z7234 u82 82),(R u76 Z608 76)⟩,⟨Z1470,(R Z5165 u106 106),Z1470,Z1470⟩,⟨Z2338,(R Z6036 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z6737,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4251 u84 84),(R Z7341 u118 118),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5310 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2521 49),(R Z6188 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3268 63),(R Z6846 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,Z6889,(R u1 Z16 1)⟩,⟨(R u15 Z760 15),(R Z4444 u106 106),Z7389,(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),(R Z5591 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2543 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3591,(R Z7014 u118 118),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1048 u22 22),Z4708,Z7673,(R Z1048 u22 22)⟩,⟨Z2019,Z5751,Z2019,Z2019⟩,⟨Z2806,Z6495,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z449 65),Z3799,Z7149,(R u65 Z449 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4881,(R Z7774 u118 118),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨(R u127 Z3049 127),Z6662,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4044,(R Z7256 u82 82),(R u79 Z658 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5189,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2361,Z6087,Z2361,Z2361⟩,⟨Z3200,Z6764,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R Z6912 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4498,Z7440,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1864 100),(R Z5637 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2597 49),Z6260,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3641,(R Z7043 u82 82),(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),Z4760,Z7691,(R Z1150 u24 24)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5832,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z2859,Z6546,Z2859,Z2859⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3848,(R Z7172 u118 118),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1390,Z4900,Z7809,Z1390⟩,⟨Z2248,Z5990,Z2248,Z2248⟩,⟨Z3091,Z6691,Z3091,Z3091⟩⟩,⟨⟨Z695,Z4168,(R Z7287 u82 82),Z695⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5256 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6130,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),Z6808,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,Z6943,(R u65 Z70 65)⟩,⟨Z934,Z4546,Z7593,Z934⟩,⟨(R Z1918 u102 102),Z5686,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2656,Z6292,Z2656,Z2656⟩⟩,⟨⟨(R u15 Z317 15),Z3710,Z7071,(R u15 Z317 15)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4783 u84 84),Z7724,(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5849 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),Z6567,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z593 76),Z3878,(R (R Z7200 u82 82) u118 118),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),Z5125,(R Z7842 u118 118),(R u76 Z1430 76)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6019,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3117,Z6716,Z3117,Z3117⟩⟩,⟨⟨Z718,(R Z4224 u84 84),Z7320,Z718⟩,⟨(R Z1628 u24 24),(R (R Z5295 u84 84) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2496,(R Z6163 u118 118),Z2496,Z2496⟩,⟨(R u127 Z3255 127),Z6833,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,Z6992,(R u65 Z128 65)⟩,⟨Z979,(R Z4664 u106 106),Z7642,Z979⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5729,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2700,(R Z6444 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u88 Z391 88),Z3758,Z7124,(R u88 Z391 88)⟩,⟨Z1280,Z4844,Z7754,Z1280⟩,⟨Z2151,Z5865,Z2151,Z2151⟩,⟨(R Z2989 u26 26),Z6611,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z612 76),Z3998,(R Z7238 u82 82),(R u76 Z612 76)⟩,⟨Z1491,Z5170,Z1491,Z1491⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z6745,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4326,Z7348,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6194 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R Z6861 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,Z6895,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4454,Z7394,(R u15 Z767 15)⟩,⟨Z1809,(R Z5601 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2547 49),(R Z6232 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,Z7026,(R u1 Z200 1)⟩,⟨(R u86 Z1057 86),Z4716,Z7678,(R u86 Z1057 86)⟩,⟨(R Z2028 u104 104),(R Z5819 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2824 63),Z6511,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z459,Z3813,Z7159,Z459⟩,⟨Z1350,(R Z4885 u106 106),Z7790,Z1350⟩,⟨Z2224,(R Z5963 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3057 127),(R Z6668 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R Z4124 u84 84),(R Z7267 u82 82),Z671⟩,⟨(R u90 Z1532 90),(R Z5218 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u38 Z2365 38),Z6092,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3213,Z6771,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R Z6916 u82 82),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4510,Z7448,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1868 100),Z5647,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2619,Z6272,Z2619,Z2619⟩⟩,⟨⟨(R u38 Z262 38),Z3647,(R Z7050 u82 82),(R u38 Z262 38)⟩,⟨(R u88 Z1156 88),Z4766,(R Z7695 u118 118),(R u88 Z1156 88)⟩,⟨Z2102,Z5836,Z2102,Z2102⟩,⟨(R Z2881 u24 24),Z6550,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z530 15),Z3859,(R Z7178 u82 82),(R u15 Z530 15)⟩,⟨Z1399,(R Z5060 u84 84),Z7814,Z1399⟩,⟨(R (R Z2266 u12 12) u36 36),Z5995,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3095,Z6699,Z3095,Z3095⟩⟩,⟨⟨Z704,Z4178,(R Z7291 u82 82),Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5263 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6138,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z6817,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,Z6973,(R u1 Z90 1)⟩,⟨Z941,Z4632,Z7611,Z941⟩,⟨Z1923,(R Z5692 u106 106),Z1923,Z1923⟩,⟨(R Z2670 u36 36),Z6319,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3722,Z7108,(R u79 Z334 79)⟩,⟨Z1235,Z4810,(R Z7730 u118 118),Z1235⟩,⟨Z2139,Z5853,Z2139,Z2139⟩,⟨(R u113 Z2952 113),Z6580,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z600 76),Z3882,(R Z7222 u82 82),(R u76 Z600 76)⟩,⟨(R u76 Z1439 76),Z5133,(R Z7846 u118 118),(R u76 Z1439 76)⟩,⟨Z2318,Z6026,Z2318,Z2318⟩,⟨Z3121,Z6722,Z3121,Z3121⟩⟩,⟨⟨Z722,(R Z4234 u84 84),Z7328,Z722⟩,⟨(R u88 Z1643 88),(R Z5299 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2504 u104 104),Z6168,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3259 127),(R Z6837 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z141,Z3543,Z6997,Z141⟩,⟨Z986,(R Z4672 u106 106),Z7648,Z986⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5734 u106 106),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u49 Z2718 49),Z6455,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,Z7129,(R u1 Z408 1)⟩,⟨(R u90 Z1318 90),Z4851,Z7758,(R u90 Z1318 90)⟩,⟨Z2155,Z5872,Z2155,Z2155⟩,⟨(R u90 Z2995 90),Z6618,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u76 Z616 76),Z4008,(R Z7243 u82 82),(R u76 Z616 76)⟩,⟨Z1495,(R Z5174 u106 106),Z1495,Z1495⟩,⟨Z2349,Z6062,Z2349,Z2349⟩,⟨Z3175,(R Z6749 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4350,Z7352,(R u79 Z746 79)⟩,⟨(R u38 Z1730 38),Z5460,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2530 113),(R Z6202 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),Z6873,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,Z6900,(R u65 Z25 65)⟩,⟨(R u79 Z787 79),Z4466,Z7412,(R u79 Z787 79)⟩,⟨(R u100 Z1847 100),Z5607,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2551 49),Z6246,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z218,Z3617,Z7030,Z218⟩,⟨Z1075,Z4722,Z7682,Z1075⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5823,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u127 Z2840 127),Z6523,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3823,Z7163,(R (R Z483 u12 12) u26 26)⟩,⟨Z1366,Z4890,Z7795,Z1366⟩,⟨Z2236,Z5970,Z2236,Z2236⟩,⟨Z3068,Z6675,Z3068,Z3068⟩⟩,⟨⟨Z685,Z4140,(R Z7278 u82 82),Z685⟩,⟨Z1536,(R (R Z5240 u84 84) u106 106),Z1536,Z1536⟩,⟨Z2377,Z6098,Z2377,Z2377⟩,⟨Z3222,(R Z6777 u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,Z6921,(R u1 Z43 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4524,Z7465,(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1873 38),Z5652,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2624 113),Z6278,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z284,Z3691,Z7058,Z284⟩,⟨(R u88 Z1162 88),(R Z4773 u84 84),Z7708,(R u88 Z1162 88)⟩,⟨Z2108,(R Z5840 u106 106),Z2108,Z2108⟩,⟨Z2912,Z6555,Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3863,(R Z7185 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5069 u84 84),Z7833,(R (R Z1415 u12 12) u26 26)⟩,⟨Z2274,Z6000,Z2274,Z2274⟩,⟨Z3106,Z6706,Z3106,Z3106⟩⟩,⟨⟨Z708,Z4188,Z7296,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5267 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6147,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6823,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,Z6978,(R u1 Z104 1)⟩,⟨(R Z965 u84 84),Z4640,(R Z7630 u118 118),(R Z965 u84 84)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5702,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2678,Z6410,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z343 79),Z3730,Z7114,(R u79 Z343 79)⟩,⟨(R Z1257 u26 26),(R Z4831 u106 106),(R Z7739 u118 118),(R Z1257 u26 26)⟩,⟨Z2143,Z5857,Z2143,Z2143⟩,⟨(R u113 Z2958 113),Z6591,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z604 76),Z3923,(R Z7228 u82 82),(R u76 Z604 76)⟩,⟨Z1455,(R Z5141 u106 106),Z7850,Z1455⟩,⟨Z2327,Z6031,Z2327,Z2327⟩,⟨(R u63 Z3127 63),Z6728,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4242 u84 84),Z7333,(R u15 Z730 15)⟩,⟨Z1655,(R Z5304 u84 84),Z1655,Z1655⟩,⟨(R u49 Z2511 49),(R Z6175 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,Z6842,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3560,Z7001,(R (R Z165 u12 12) u36 36)⟩,⟨(R Z995 u24 24),Z4684,Z7654,(R Z995 u24 24)⟩,⟨(R u38 Z1944 38),Z5738,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2743 113),Z6474,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3769,Z7134,(R u1 Z424 1)⟩,⟨(R u90 Z1326 90),Z4856,Z7762,(R u90 Z1326 90)⟩,⟨Z2189,Z5895,Z2189,Z2189⟩,⟨(R u90 Z3009 90),(R Z6623 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4028,(R Z7247 u82 82),(R u15 Z622 15)⟩,⟨Z1500,Z5178,Z1500,Z1500⟩,⟨(R u38 Z2353 38),Z6067,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3190,(R Z6754 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z750 79),Z4360,Z7359,(R u79 Z750 79)⟩,⟨Z1785,(R Z5490 u106 106),Z1785,Z1785⟩,⟨(R u113 Z2534 113),(R Z6212 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z6878,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3316,(R Z6883 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4426,(R Z7375 u118 118),(R u79 Z755 79)⟩,⟨(R u100 Z1796 100),Z5505,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2540 113),(R Z6222 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3578,Z7011,(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1044 u22 22),Z4696,Z7664,(R Z1044 u22 22)⟩,⟨Z1990,Z5748,Z1990,Z1990⟩,⟨(R u38 Z2756 38),Z6490,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3793,(R Z7143 u118 118),(R u65 Z441 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4878,Z7767,(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2210,Z5923,Z2210,Z2210⟩,⟨(R u63 Z3036 63),Z6655,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4038,(R Z7253 u82 82),(R u79 Z648 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5186,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2358,Z6082,Z2358,Z2358⟩,⟨Z3197,(R Z6761 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z6907 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R Z4486 u106 106),Z7431,(R u79 Z793 79)⟩,⟨(R u100 Z1858 100),(R Z5634 u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2594,Z6255,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R Z7036 u118 118),(R u65 Z232 65)⟩,⟨Z1129,(R Z4751 u84 84),(R Z7687 u118 118),Z1129⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5828,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u127 Z2850 127),Z6538,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3842,Z7169,(R u90 Z491 90)⟩,⟨Z1382,Z4897,(R Z7806 u118 118),Z1382⟩,⟨Z2242,Z5986,Z2242,Z2242⟩,⟨Z3086,(R Z6684 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z692,Z4160,(R Z7284 u82 82),Z692⟩,⟨(R u86 Z1541 86),(R (R Z5251 u84 84) u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6108,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3228 u118 118),Z6789,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,Z6931,(R u65 Z65 65)⟩,⟨Z922,Z4540,Z7577,Z922⟩,⟨Z1912,Z5662,Z1912,Z1912⟩,⟨(R u113 Z2636 113),(R Z6288 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z300,Z3703,Z7065,Z300⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4780 u84 84),Z7719,(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5846 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2927 49),(R Z6563 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,(R Z7194 u82 82),(R u79 Z555 79)⟩,⟨(R u90 Z1424 90),Z5116,(R Z7838 u118 118),(R u90 Z1424 90)⟩,⟨(R u100 Z2285 100),Z6014,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3113,Z6713,Z3113,Z3113⟩⟩,⟨⟨Z715,(R Z4210 u84 84),Z7304,Z715⟩,⟨Z1618,(R Z5291 u84 84),Z1618,Z1618⟩,⟨Z2477,Z6158,Z2477,Z2477⟩,⟨(R u127 Z3252 127),Z6828,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,Z6988,(R u65 Z118 65)⟩,⟨Z973,(R Z4656 u106 106),Z7639,Z973⟩,⟨(R u38 Z1933 38),(R Z5725 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u100 Z2687 100),Z6430,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u40 Z366 40),Z3739,Z7120,(R u40 Z366 40)⟩,⟨(R u90 Z1265 90),Z4841,Z7745,(R u90 Z1265 90)⟩,⟨Z2148,Z5862,Z2148,Z2148⟩,⟨Z2977,Z6600,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z609 76),Z3980,(R Z7235 u82 82),(R u76 Z609 76)⟩,⟨Z1471,Z5166,Z1471,Z1471⟩,⟨Z2339,Z6038,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6738,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4252 u84 84),Z7342,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5311 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2522 49),(R Z6190 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3269 63),Z6847,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z6890,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z4448,(R Z7390 u118 118),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),Z5594,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2544 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3601,Z7015,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u86 Z1051 86),Z4710,Z7674,(R u86 Z1051 86)⟩,⟨(R Z2024 u104 104),Z5752,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),Z6496,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3800,(R Z7150 u118 118),(R u65 Z450 65)⟩,⟨Z1341,Z4882,Z7782,Z1341⟩,⟨Z2218,Z5955,Z2218,Z2218⟩,⟨(R u127 Z3050 127),Z6663,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4046,(R Z7260 u82 82),(R u79 Z659 79)⟩,⟨(R u90 Z1527 90),Z5191,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u38 Z2362 38),Z6088,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3201,Z6767,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3392,(R Z6913 u82 82),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4500,Z7441,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5638,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2598 49),Z6262,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3642,(R Z7047 u82 82),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R Z4761 u106 106),Z7692,(R Z1151 u24 24)⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨(R u40 Z2865 40),Z6547,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u90 Z502 90),Z3849,(R Z7173 u82 82),(R u90 Z502 90)⟩,⟨Z1392,Z4901,(R Z7810 u118 118),Z1392⟩,⟨Z2254,Z5991,Z2254,Z2254⟩,⟨Z3092,(R Z6694 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z696,Z4170,(R (R Z7288 u82 82) u118 118),Z696⟩,⟨(R u90 Z1545 90),(R Z5257 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6131,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),Z6814,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3489,Z6968,(R Z87 u82 82)⟩,⟨Z935,Z4550,(R Z7595 u118 118),Z935⟩,⟨(R Z1919 u102 102),(R Z5689 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2662,Z6310,Z2662,Z2662⟩⟩,⟨⟨(R u15 Z320 15),Z3713,(R Z7080 u118 118),(R u15 Z320 15)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4805,Z7726,(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2135,(R Z5850 u106 106),Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6568,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z594 76),Z3879,(R Z7201 u82 82),(R u76 Z594 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5127,Z7843,(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2295,(R Z6022 u118 118),Z2295,Z2295⟩,⟨Z3118,Z6719,Z3118,Z3118⟩⟩,⟨⟨Z719,(R (R Z4226 u84 84) u106 106),Z7321,Z719⟩,⟨Z1629,(R (R Z5296 u84 84) u106 106),Z1629,Z1629⟩,⟨(R Z2501 u104 104),(R Z6164 u118 118),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3256 127),Z6834,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,Z6993,(R u65 Z129 65)⟩,⟨Z980,(R Z4666 u106 106),Z7644,Z980⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5730,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u49 Z2706 49),Z6446,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3759,Z7125,(R u88 Z393 88)⟩,⟨Z1287,Z4845,Z7755,Z1287⟩,⟨Z2152,Z5869,Z2152,Z2152⟩,⟨(R Z2990 u26 26),Z6612,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u76 Z613 76),Z4002,(R Z7239 u82 82),(R u76 Z613 76)⟩,⟨Z1492,Z5171,Z1492,Z1492⟩,⟨Z2345,Z6054,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z6746 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4340,Z7349,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6195 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),Z6869,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z6896,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),Z4456,(R Z7395 u118 118),(R u15 Z768 15)⟩,⟨Z1811,Z5603,Z1811,Z1811⟩,⟨(R u49 Z2548 49),Z6234,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3614,Z7027,(R u1 Z201 1)⟩,⟨(R u86 Z1058 86),Z4718,Z7679,(R u86 Z1058 86)⟩,⟨Z2029,(R Z5820 u106 106),Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6514,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3814,Z7160,(R (R Z480 u12 12) u26 26)⟩,⟨Z1355,(R Z4886 u106 106),(R Z7792 u118 118),Z1355⟩,⟨Z2229,(R Z5964 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6670,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z677,Z4130,(R Z7268 u82 82),Z677⟩,⟨(R u90 Z1533 90),(R Z5219 u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u38 Z2366 38),(R Z6094 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3215,Z6774,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z6917,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4511,Z7449,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5648,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2621 113),Z6274,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3649,(R (R Z7051 u82 82) u118 118),(R Z268 u22 22)⟩,⟨(R u88 Z1158 88),Z4767,Z7696,(R u88 Z1158 88)⟩,⟨Z2104,Z5837,Z2104,Z2104⟩,⟨(R u88 Z2892 88),Z6551,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3860,(R Z7180 u82 82),(R u15 Z531 15)⟩,⟨Z1401,(R Z5061 u84 84),(R Z7815 u118 118),Z1401⟩,⟨(R (R Z2267 u12 12) u36 36),Z5996,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3096,(R Z6702 u118 118),Z3096,Z3096⟩⟩,⟨⟨Z705,Z4180,(R (R Z7292 u82 82) u118 118),Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5264 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6139,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z6818,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,Z6974,(R u1 Z91 1)⟩,⟨Z960,Z4634,Z7622,Z960⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5693,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R Z2671 u36 36),Z6330,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z335 79),Z3725,Z7109,(R u79 Z335 79)⟩,⟨Z1247,Z4811,Z7731,Z1247⟩,⟨Z2140,Z5854,Z2140,Z2140⟩,⟨(R u113 Z2953 113),Z6583,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z601 76),Z3885,(R (R Z7225 u82 82) u118 118),(R u76 Z601 76)⟩,⟨Z1447,Z5134,Z7847,Z1447⟩,⟨Z2319,Z6027,Z2319,Z2319⟩,⟨Z3122,Z6723,Z3122,Z3122⟩⟩,⟨⟨Z723,(R Z4236 u84 84),(R Z7330 u118 118),Z723⟩,⟨Z1645,(R Z5300 u84 84),Z1645,Z1645⟩,⟨(R Z2505 u104 104),(R Z6170 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3260 127),Z6838,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3553,Z6998,(R Z162 u12 12)⟩,⟨Z990,Z4676,Z7649,Z990⟩,⟨(R u38 Z1941 38),(R Z5735 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2719 49),Z6456,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3764,Z7131,(R u1 Z414 1)⟩,⟨(R u90 Z1320 90),(R Z4852 u106 106),Z7759,(R u90 Z1320 90)⟩,⟨Z2156,Z5879,Z2156,Z2156⟩,⟨(R u90 Z2998 90),Z6619,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u76 Z617 76),Z4018,(R Z7244 u82 82),(R u76 Z617 76)⟩,⟨Z1496,(R Z5175 u106 106),Z1496,Z1496⟩,⟨(R u38 Z2350 38),Z6063,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3177,(R Z6751 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4354,Z7354,(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),Z5462,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2531 113),(R Z6203 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),Z6875,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3342,(R Z6901 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z788 79),Z4468,Z7422,(R u79 Z788 79)⟩,⟨(R u100 Z1848 100),Z5626,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2569 113),Z6248,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,Z7031,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4724,(R Z7683 u118 118),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2038 40),Z5824,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z2841 127),(R Z6526 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3827,Z7164,(R Z484 u26 26)⟩,⟨Z1369,Z4891,(R Z7796 u118 118),Z1369⟩,⟨Z2237,Z5978,Z2237,Z2237⟩,⟨Z3071,Z6678,Z3071,Z3071⟩⟩,⟨⟨Z688,Z4142,(R Z7279 u82 82),Z688⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5243 u84 84),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2378,Z6099,Z2378,Z2378⟩,⟨(R Z3224 u118 118),Z6778,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,Z6922,(R u1 Z44 1)⟩,⟨(R Z887 u22 22),(R Z4526 u106 106),Z7467,(R Z887 u22 22)⟩,⟨(R u38 Z1874 38),(R Z5656 u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2632 113),Z6280,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3694,Z7060,(R u86 Z285 86)⟩,⟨(R u88 Z1165 88),(R Z4776 u84 84),Z7709,(R u88 Z1165 88)⟩,⟨Z2109,(R Z5841 u106 106),Z2109,Z2109⟩,⟨(R u49 Z2914 49),Z6558,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3864,(R (R Z7186 u82 82) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1416 u26 26),(R Z5070 u84 84),Z7834,(R Z1416 u26 26)⟩,⟨(R u76 Z2275 76),Z6006,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3108,Z6707,Z3108,Z3108⟩⟩,⟨⟨Z710,(R Z4194 u84 84),Z7297,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5285 u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6150,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6824,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z113,Z3508,Z6979,Z113⟩,⟨(R Z966 u84 84),Z4644,Z7631,(R Z966 u84 84)⟩,⟨(R u38 Z1929 38),Z5703,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u100 Z2679 100),Z6411,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3732,(R Z7116 u118 118),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),Z4832,Z7740,(R Z1259 u26 26)⟩,⟨Z2144,Z5858,Z2144,Z2144⟩,⟨Z2965,(R Z6594 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z605 76),Z3931,(R Z7230 u82 82),(R u76 Z605 76)⟩,⟨Z1456,Z5144,(R Z7851 u118 118),Z1456⟩,⟨Z2328,Z6032,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z6729 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4246 u84 84),Z7338,(R u15 Z731 15)⟩,⟨Z1659,(R Z5307 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2514 49),(R Z6182 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z6843,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3561,Z7005,(R (R Z166 u12 12) u36 36)⟩,⟨(R Z996 u24 24),Z4686,Z7655,(R Z996 u24 24)⟩,⟨Z1977,Z5739,Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6476,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3771,(R Z7135 u118 118),(R u1 Z426 1)⟩,⟨(R u90 Z1327 90),Z4857,Z7763,(R u90 Z1327 90)⟩,⟨Z2191,Z5903,Z2191,Z2191⟩,⟨(R Z3012 u106 106),(R Z6624 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z634 15),Z4030,(R Z7248 u82 82),(R u15 Z634 15)⟩,⟨Z1503,Z5179,Z1503,Z1503⟩,⟨Z2354,Z6068,Z2354,Z2354⟩,⟨Z3192,(R Z6756 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z751 79),Z4362,(R Z7360 u118 118),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R Z5491 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2535 113),(R Z6214 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),(R Z6879 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38130 ok38130)
