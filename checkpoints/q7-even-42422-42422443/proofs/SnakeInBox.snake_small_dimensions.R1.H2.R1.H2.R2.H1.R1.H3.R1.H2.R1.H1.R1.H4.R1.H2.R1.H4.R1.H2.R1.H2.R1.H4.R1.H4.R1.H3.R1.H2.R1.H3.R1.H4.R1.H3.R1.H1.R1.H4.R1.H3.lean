import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s18907 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10469507100) (lf 90117) (lf 90117)) (node (lf 7852204083) (lf 122609103093816) (lf 7852204083) (lf 7852204083)) (node (lf 16980353243) (lf 1099008059235991656) (lf 16980353243) (lf 16980353243)) (lf 3375377)) (node (node (lf 1206973497100812292) (lf 9150593966940080570422) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1564859) (lf 1004421478253002834) (lf 1564859) (lf 1564859)) (lf 6912794663) (lf 3359055)) (node (node (lf 12282159239) (lf 136353267253326) (lf 12282159239) (lf 12282159239)) (node (lf 99740291233317385788735498) (lf 909808493555810324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 139104933028069) (lf 3539327)) (node (node (lf 778255) (lf 882810540257738772) (lf 778255) (lf 778255)) (node (lf 118211661586583) (lf 882808885621522488) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245805) (lf 1008892084880637968))) (node (node (node (lf 7158066364012550996100) (lf 136349911810076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104465887019158) (lf 882810542942093372) (lf 104465887019158) (lf 104465887019158)) (lf 1827023) (lf 3195173)) (node (node (lf 13892706443) (lf 9298276008120105762874) (lf 13892706443) (lf 13892706443)) (node (lf 1613893) (lf 120953259155548) (lf 1613893) (lf 1613893)) (lf 16846266603) (lf 3293533)) (node (node (lf 119307817394325) (lf 138553095848026) (lf 119307817394325) (lf 119307817394325)) (node (lf 1941725) (lf 882786897804951572) (lf 1941725) (lf 1941725)) (lf 16577880279) (lf 1116999920441557020)) (node (node (lf 8191210140627507527822) (lf 81370840555540) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 66526426767385) (lf 108858631045176) (lf 66526426767385) (lf 66526426767385)) (lf 1007735) (lf 917520))) (node (node (node (lf 2617434119) (lf 13422362670) (lf 2617434119) (lf 2617434119)) (node (lf 94905178124558541550665754) (lf 1004421477313478724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 942183) (lf 3359035)) (node (node (lf 10403094675) (lf 1135024762163740736) (lf 10403094675) (lf 10403094675)) (node (lf 127007486189767) (lf 9002677717688710758412) (lf 127007486189767) (lf 127007486189767)) (lf 1941733) (lf 3342697)) (node (node (lf 14698111115) (lf 1117015860944175200) (lf 14698111115) (lf 14698111115)) (node (lf 13893165199) (lf 7231925411090868355114) (lf 13893165199) (lf 13893165199)) (lf 113643749955257345633878072) (lf 136352529055808)) (node (node (lf 1466531) (lf 882810541734133802) (lf 1466531) (lf 1466531)) (node (lf 1117012018962432152) (lf 1099008059235991608) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2023663) (lf 819738702581776408))) (node (node (node (lf 5033271307) (lf 138546787516462) (lf 5033271307) (lf 5033271307)) (node (lf 8389107771) (lf 108858631249990) (lf 8389107771) (lf 8389107771)) (lf 7852597349) (lf 3260741)) (node (node (lf 702645114753925252) (lf 136352864600136) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 13490512069) (lf 972854492306014220) (lf 13490512069) (lf 13490512069)) (lf 7852679219) (lf 3375481)) (node (node (lf 103914654638229) (lf 945832893937762316) (lf 103914654638229) (lf 103914654638229)) (node (lf 133605361344659) (lf 1098976173398360114) (lf 133605361344659) (lf 133605361344659)) (lf 16980599027) (lf 1008926169741606979)) (node (node (lf 1548429) (lf 1004413779524010034) (lf 1548429) (lf 1548429)) (node (lf 9224371956933029675162) (lf 7969903274725300846660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050849) (lf 10201464856)))) (node (node (node (node (lf 9518817189505810874372) (lf 109961632350236) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7852154901) (lf 118760074313784) (lf 7852154901) (lf 7852154901)) (lf 15101304989) (lf 3326229)) (node (node (lf 10537246859) (lf 1008908577555349562) (lf 10537246859) (lf 10537246859)) (node (lf 96718788228421268288241696) (lf 1062964968028889170) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 66528037642343) (lf 3277139)) (node (node (lf 1253401) (lf 981897975981359182) (lf 1253401) (lf 1253401)) (node (lf 15772377291) (lf 1062930883168108564) (lf 15772377291) (lf 15772377291)) (lf 136355885498596) (lf 119859854393360)) (node (node (lf 1319055) (lf 1004411578487455764) (lf 1319055) (lf 1319055)) (node (lf 9076798002144061472918) (lf 990895278289027128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104664527069) (lf 100059853537296))) (node (node (node (lf 4630618117) (lf 981870488190664732) (lf 4630618117) (lf 4630618117)) (node (lf 4362543159) (lf 909830485197799484) (lf 4362543159) (lf 4362543159)) (lf 106390194929471084095537184) (lf 3326245)) (node (node (lf 149534722342924) (lf 963883575726948416) (lf 149534722342924) (lf 149534722342924)) (node (lf 1459221259480481796) (lf 1098999268176199772) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16846250187) (lf 3408225)) (node (node (lf 1269787) (lf 16643981424) (lf 1269787) (lf 1269787)) (node (lf 15906414733) (lf 891794097059708948) (lf 15906414733) (lf 15906414733)) (lf 16577650871) (lf 123158389325870)) (node (node (lf 6509830173) (lf 1062972117538930708) (lf 6509830173) (lf 6509830173)) (node (lf 136904298930391) (lf 111057654333496) (lf 136904298930391) (lf 136904298930391)) (lf 974943) (lf 1135026961187029008))) (node (node (node (lf 1630343) (lf 13825065006) (lf 1630343) (lf 1630343)) (node (lf 138001394393267) (lf 122608700686404) (lf 138001394393267) (lf 138001394393267)) (lf 1925349) (lf 3277117)) (node (node (lf 14161207443) (lf 1117015860944044096) (lf 14161207443) (lf 14161207443)) (node (lf 118211393151111) (lf 9002812825677532119052) (lf 118211393151111) (lf 118211393151111)) (lf 7584211023) (lf 3342701)) (node (node (lf 18143888187405) (lf 122607492390962) (lf 18143888187405) (lf 18143888187405)) (node (lf 1843401) (lf 93465468141610) (lf 1843401) (lf 1843401)) (lf 140754200477940) (lf 1008919579315667022)) (node (node (lf 1400875) (lf 972882534281707562) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 882808888037507132) (lf 51133398278219) (lf 51133398278219)) (lf 2105473) (lf 10201071640))) (node (node (node (lf 11476770955) (lf 963870381587300406) (lf 11476770955) (lf 11476770955)) (node (lf 68723839311901) (lf 945866978798223434) (lf 68723839311901) (lf 68723839311901)) (lf 7315693637) (lf 3211591)) (node (node (lf 85772108734596) (lf 963880278936961096) (lf 85772108734596) (lf 85772108734596)) (node (lf 14564270279) (lf 882786895388786708) (lf 14564270279) (lf 14564270279)) (lf 16846332147) (lf 3539321)) (node (node (lf 6936696433977169445004) (lf 1004423672578670604) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1089990970752647314) (lf 7305793456577180106802) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16846315739) (lf 1117015865977405536)) (node (node (lf 11142328850567594852366) (lf 1004423675128807474) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725987057755) (lf 1062957271447568452) (lf 68725987057755) (lf 68725987057755)) (lf 3187075) (lf 8265123213309972791320)))) (node (node (node (node (lf 1597573) (lf 9150485866255372320796) (lf 1597573) (lf 1597573)) (node (lf 958521) (lf 12818645048) (lf 958521) (lf 958521)) (lf 1826911) (lf 3473693)) (node (node (lf 1286285) (lf 7896107285733515526202) (lf 1286285) (lf 1286285)) (node (lf 565315) (lf 118760074444888) (lf 565315) (lf 565315)) (lf 13282160193960349040712) (lf 3539287)) (node (node (lf 84628054252200188107210772) (lf 119861129461846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1663173) (lf 7453331363877431509012) (lf 1663173) (lf 1663173)) (lf 8121147507) (lf 927848735823216664)) (node (node (lf 1269903) (lf 945837291984273428) (lf 1269903) (lf 1269903)) (node (lf 66526963769431) (lf 909834881834975288) (lf 66526963769431) (lf 66526963769431)) (lf 9445872513900345131196) (lf 524304))) (node (node (node (lf 1155205) (lf 9298275991627431346204) (lf 1155205) (lf 1155205)) (node (lf 66524816023607) (lf 122608163815484) (lf 66524816023607) (lf 66524816023607)) (lf 17248821465) (lf 3326251)) (node (node (lf 1204243) (lf 1135020364117164096) (lf 1204243) (lf 1204243)) (node (lf 1026930679425286276) (lf 129757338239080) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1639378441600868458) (lf 3514795)) (node (node (lf 6107389979) (lf 9150566962934502342742) (lf 6107389979) (lf 6107389979)) (node (lf 12322920488879339946054) (lf 9003001981259928535060) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 66528306077785) (lf 13087719478)) (node (node (lf 4362346513) (lf 107758515421222) (lf 4362346513) (lf 4362346513)) (node (lf 136903762043033) (lf 990910671452045368) (lf 136903762043033) (lf 136903762043033)) (lf 2105591) (lf 702645109048705048))) (node (node (node (lf 1646727) (lf 14630469678) (lf 1646727) (lf 1646727)) (node (lf 9224227824150620029082) (lf 1098986074036666436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1925351) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 1135043453861691456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8486466154191170060422) (lf 972854491232010252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911055) (lf 3441009)) (node (node (lf 51131384569877) (lf 105012756152332) (lf 51131384569877) (lf 51131384569877)) (node (lf 12470512453668972421186) (lf 846774590507515954) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 140754200461528) (lf 14631329882)) (node (node (lf 15771984011) (lf 122606955855914) (lf 15771984011) (lf 15771984011)) (node (lf 121510733439179) (lf 7969903270327254335548) (lf 121510733439179) (lf 121510733439179)) (lf 8658067521) (lf 109961363914776))) (node (node (node (lf 11476885643) (lf 109963377180726) (lf 11476885643) (lf 11476885643)) (node (lf 16980091067) (lf 1004421477716131914) (lf 16980091067) (lf 16980091067)) (lf 827461) (lf 3342663)) (node (node (lf 5838659603) (lf 1008916275210747976) (lf 5838659603) (lf 5838659603)) (node (lf 1777865) (lf 801722101290909716) (lf 1777865) (lf 1777865)) (lf 16577880243) (lf 3416479)) (node (node (lf 8117414155484147122316) (lf 1098955282677751820) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 65426915254355) (lf 9002893911361545863218) (lf 65426915254355) (lf 65426915254355)) (lf 16846119099) (lf 702645106632753168)) (node (node (lf 102816619585683) (lf 122608163455032) (lf 102816619585683) (lf 102816619585683)) (node (lf 1567320846489067610) (lf 9002983996548232970314) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3285391) (lf 6863008536317934354460)))) (node (node (node (node (lf 1204363) (lf 117658213859356) (lf 1204363) (lf 1204363)) (node (lf 11363716799950966112276) (lf 129749620613176) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 778319) (lf 3440927)) (node (node (lf 3154255887) (lf 12483166266) (lf 3154255887) (lf 3154255887)) (node (lf 1614019) (lf 1062968266563772504) (lf 1614019) (lf 1614019)) (lf 7315742763) (lf 3391835)) (node (node (lf 10268893333) (lf 138552827412566) (lf 10268893333) (lf 10268893333)) (node (lf 13624713357) (lf 9002857866071852417044) (lf 13624713357) (lf 13624713357)) (lf 16712130803) (lf 107212585173016)) (node (node (lf 1564823) (lf 1004421474092253204) (lf 1564823) (lf 1564823)) (node (lf 66526426882073) (lf 107759119401016) (lf 66526426882073) (lf 66526426882073)) (lf 9445872510601273245884) (lf 1117002666804314128))) (node (node (node (lf 13221601413) (lf 113254932676654) (lf 13221601413) (lf 13221601413)) (node (lf 8120639513) (lf 1004413780731969604) (lf 8120639513) (lf 8120639513)) (lf 843877) (lf 3408183)) (node (node (lf 3422773267) (lf 917568) (lf 3422773267) (lf 3422773267)) (node (lf 98531217821735768226848834) (lf 1099008066416705644) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16980484331) (lf 3260771)) (node (node (lf 14698127515) (lf 1135024762163953750) (lf 14698127515) (lf 14698127515)) (node (lf 13893198023) (lf 118753161838630) (lf 13893198023) (lf 13893198023)) (lf 113643749955258445950943320) (lf 102265521045562)) (node (node (lf 15100813469) (lf 122610311200806) (lf 15100813469) (lf 15100813469)) (node (lf 136903761928345) (lf 120953259130936) (lf 136903761928345) (lf 136903761928345)) (lf 2056439) (lf 819738699360550936))) (node (node (node (lf 109961364422788) (lf 16912449582) (lf 109961364422788) (lf 109961364422788)) (node (lf 4362575931) (lf 1004413780866187334) (lf 4362575931) (lf 4362575931)) (lf 1990819) (lf 3547567)) (node (node (lf 10182728842672787832836) (lf 117661166649416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 57729259987013) (lf 1098955282677432332) (lf 57729259987013) (lf 57729259987013)) (lf 1657395039200723052) (lf 3539313)) (node (node (lf 86322065875085) (lf 882810539720867852) (lf 86322065875085) (lf 86322065875085)) (node (lf 102158438020456222074355730) (lf 972875381952938034) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8255332443) (lf 1597552)) (node (node (lf 1941675) (lf 882810542271004722) (lf 1941675) (lf 1941675)) (node (lf 120410684874907) (lf 9002983988851651575868) (lf 120410684874907) (lf 120410684874907)) (lf 8657969249) (lf 113259898847256))) (node (node (node (lf 1155085) (lf 136351656640566) (lf 1155085) (lf 1155085)) (node (lf 532543) (lf 122609103339594) (lf 532543) (lf 532543)) (lf 134156258156740) (lf 3244363)) (node (node (lf 12282175639) (lf 117661569302606) (lf 12282175639) (lf 12282175639)) (node (lf 12175328519692063694914) (lf 7969795161945964691476) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2007157) (lf 3359103)) (node (node (lf 778273) (lf 1004400583371014164) (lf 778273) (lf 778273)) (node (lf 119311441748167) (lf 9002983983354093436978) (lf 119311441748167) (lf 119311441748167)) (lf 68727329235005) (lf 1116976278524854288)) (node (node (lf 1089971177395601554) (lf 108858027065400) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1567320846489067548) (lf 1062968266563846232) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3178765) (lf 102265050841116))))) (node (node (node (node (node (lf 155653) (lf 1008892084880932892) (lf 155653) (lf 155653)) (node (lf 499763) (lf 115455096930360) (lf 499763) (lf 499763)) (lf 14832853149) (lf 3457297)) (node (node (lf 1206980094371930122) (lf 927843783054721082) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1564855) (lf 1004423677276291154) (lf 1564855) (lf 1564855)) (lf 16040911047) (lf 3490127)) (node (node (lf 14429642887) (lf 8043744299713359953998) (lf 14429642887) (lf 14429642887)) (node (lf 14698537163) (lf 972858889278521364) (lf 14698537163) (lf 14698537163)) (lf 1135043461982863588) (lf 102265520603152)) (node (node (lf 86441664369572614215221262) (lf 882786897200971796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9076798002144061571270) (lf 891816085010481208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105067245789) (lf 1134992876326060048))) (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (node (lf 135252682399922) (lf 882808887433527356) (lf 135252682399922) (lf 135252682399922)) (lf 1843297) (lf 3227941)) (node (node (lf 13892706439) (lf 13422362688) (lf 13892706439) (lf 13892706439)) (node (lf 1459221259681833026) (lf 122610311299164) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 15906726091) (lf 3342685)) (node (node (lf 14563877013) (lf 15033303136) (lf 14563877013) (lf 14563877013)) (node (lf 1810573) (lf 8707745989688981749780) (lf 1810573) (lf 1810573)) (lf 16577880247) (lf 1335342)) (node (node (lf 2214830105) (lf 122605479460884) (lf 2214830105) (lf 2214830105)) (node (lf 12691900407449987498056) (lf 1062958370958917688) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1007727) (lf 16643981328))) (node (node (node (lf 4765048839) (lf 963880277192015918) (lf 4765048839) (lf 4765048839)) (node (lf 94905178124558541550600218) (lf 990899676537126980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 942187) (lf 3440955)) (node (node (lf 12013707411) (lf 1008926169741606976) (lf 12013707411) (lf 12013707411)) (node (lf 127008023060679) (lf 76969572352012) (lf 127008023060679) (lf 127008023060679)) (lf 2072813) (lf 3178861)) (node (node (lf 14698373275) (lf 1135030259722092640) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092016033906830) (lf 9002812842170206535722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905775554777) (lf 13423370312)) (node (node (lf 19596607492) (lf 882798991828877354) (lf 19596607492) (lf 19596607492)) (node (lf 9150593986187843141784) (lf 7305793462074738245692) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2023647) (lf 9150404799263056248856))) (node (node (node (lf 5033517067) (lf 1135043453861691438) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860061) (lf 122608834904134) (lf 68723570860061) (lf 68723570860061)) (lf 7047258181) (lf 3293509)) (node (node (lf 85772108734610) (lf 138551887888456) (lf 85772108734610) (lf 85772108734610)) (node (lf 13490512069) (lf 9002983962463372509196) (lf 13490512069) (lf 13490512069)) (lf 8255332435) (lf 3424633)) (node (node (lf 103914386137229) (lf 972882532268441612) (lf 103914386137229) (lf 103914386137229)) (node (lf 1089990970954113218) (lf 7231970451485188653106) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16980599019) (lf 1008926176385433690)) (node (node (lf 1941693) (lf 1004418177570586674) (lf 1941693) (lf 1941693)) (node (lf 9224371956933029609626) (lf 7969939303522319876164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249018081) (lf 136349643374616)))) (node (node (node (node (lf 1106053) (lf 7896107269240841109532) (lf 1106053) (lf 1106053)) (node (lf 499769) (lf 118753631862840) (lf 499769) (lf 499769)) (lf 139103322218653) (lf 3424537)) (node (node (lf 1155211) (lf 102262098100282) (lf 1155211) (lf 1155211)) (node (lf 11806492703664705601568) (lf 1099000918718709842) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 66528037642341) (lf 3342675)) (node (node (lf 48932092846101) (lf 9298167932724164952142) (lf 48932092846101) (lf 48932092846101)) (node (lf 14698504331) (lf 1098959680723943444) (lf 14698504331) (lf 14698504331)) (lf 138554908754148) (lf 878287699444989976)) (node (node (lf 1564833) (lf 909832138022010900) (lf 1564833) (lf 1564833)) (node (lf 9076798001593970114710) (lf 103361072824376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664527037) (lf 12214255632))) (node (node (node (lf 172037) (lf 1008892085954936860) (lf 172037) (lf 172037)) (node (lf 3825655833) (lf 1004418178241675324) (lf 3825655833) (lf 3825655833)) (lf 12987084341976450695200) (lf 3162407)) (node (node (lf 1224996691971784716) (lf 981897974504865856) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 15369576645) (lf 1098999263142862940) (lf 15369576645) (lf 15369576645)) (lf 15772246187) (lf 3440993)) (node (node (lf 1946378259) (lf 16912449648) (lf 1946378259) (lf 1946378259)) (node (lf 1062970471896088716) (lf 9002902902068126203924) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 9150697582724241866934) (lf 136352529055790)) (node (node (lf 2214797329) (lf 1099000914557960212) (lf 2214797329) (lf 2214797329)) (node (lf 123709622509721) (lf 1062960569982206008) (lf 123709622509721) (lf 123709622509721)) (lf 909407) (lf 1117015860944044048))) (node (node (node (lf 13355835527) (lf 1008919572671741998) (lf 13355835527) (lf 13355835527)) (node (lf 138001260109995) (lf 1062957277017636932) (lf 138001260109995) (lf 138001260109995)) (lf 1990885) (lf 3350935)) (node (node (lf 12013756563) (lf 1135030259721961536) (lf 12013756563) (lf 12013756563)) (node (lf 8486466157489772093634) (lf 882782497342423052) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7584210991) (lf 3285391)) (node (node (lf 51129505521677) (lf 860268902083624972) (lf 51129505521677) (lf 51129505521677)) (node (lf 15034073288) (lf 1062942977796014122) (lf 15034073288) (lf 15034073288)) (lf 1153058410315284696) (lf 1117005970372755534)) (node (node (lf 1342130966965346314) (lf 972870984376451114) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 67626206978131) (lf 9002893916859104002108) (lf 67626206978131) (lf 67626206978131)) (lf 8658067577) (lf 1008889885857677336))) (node (node (node (lf 13624254603) (lf 1008906378532094006) (lf 13624254603) (lf 13624254603)) (node (lf 8389107741) (lf 1004418179181199434) (lf 8389107741) (lf 8389107741)) (lf 893029) (lf 3227975)) (node (node (lf 1237015) (lf 9150548940839411433544) (lf 1237015) (lf 1237015)) (node (lf 14564270277) (lf 6567806583544469602324) (lf 14564270277) (lf 14564270277)) (lf 16443662547) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 76972794044428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8929206034056095482002) (lf 7748515314347014651954) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315707) (lf 1135030264486920288)) (node (node (lf 1466419) (lf 122607492726834) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 9003074065242245660740) (lf 53332555816989) (lf 53332555816989)) (lf 3219847) (lf 9150593950447406153752)))) (node (node (node (node (lf 1138823) (lf 9298059818845317169180) (lf 1138823) (lf 1138823)) (node (lf 499733) (lf 6980100152) (lf 499733) (lf 499733)) (lf 794719) (lf 3490077)) (node (node (lf 1171471) (lf 113262180548666) (lf 1171471) (lf 1171471)) (node (lf 581699) (lf 118754235899992) (lf 581699) (lf 581699)) (lf 13282196222757368004680) (lf 3178841)) (node (node (lf 10330573028832560988180) (lf 123159664394326) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1810635) (lf 7748479269057321205780) (lf 1810635) (lf 1810635)) (lf 8121147479) (lf 13087473688)) (node (node (lf 1564827) (lf 1004418175557320724) (lf 1564827) (lf 1564827)) (node (lf 53332287348761) (lf 945863679390810168) (lf 53332287348761) (lf 53332287348761)) (lf 9445872513900345000124) (lf 123151745286160))) (node (node (node (lf 1220741) (lf 12214255662) (lf 1220741) (lf 1220741)) (node (lf 66524279136281) (lf 891820484734795844) (lf 66524279136281) (lf 66524279136281)) (lf 15101272225) (lf 3359023)) (node (node (lf 3422724115) (lf 14362001472) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 134153237332072) (lf 1630279) (lf 1630279)) (lf 1639378441399517284) (lf 3539297)) (node (node (lf 10537361555) (lf 1008923971792142422) (lf 10537361555) (lf 10537361555)) (node (lf 12322848423038629232654) (lf 9003074038853966594068) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 66528306077753) (lf 981891933365026870)) (node (node (lf 6509830161) (lf 122608700391462) (lf 6509830161) (lf 6509830161)) (node (lf 136904298930377) (lf 118754235842616) (lf 136904298930377) (lf 136904298930377)) (lf 2105583) (lf 85772107743256))) (node (node (node (lf 1253509) (lf 15033172014) (lf 1253509) (lf 1253509)) (node (lf 9224227824150619963546) (lf 1098986069003329604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990887) (lf 3473729)) (node (node (lf 1220629) (lf 113263120072776) (lf 1220629) (lf 1220629)) (node (lf 8486466157489704943750) (lf 990868890009927692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407344877774) (lf 3457393)) (node (node (lf 51131384569869) (lf 76972189745164) (lf 51131384569869) (lf 51131384569869)) (node (lf 12470404365078690807826) (lf 882803388063350834) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2056315) (lf 15033172035)) (node (node (lf 1053944578863022218) (lf 1062972119015325738) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 138003542139091) (lf 909830485801779260) (lf 138003542139091) (lf 138003542139091)) (lf 8658034801) (lf 7896107267041817853976))) (node (node (node (lf 13624369291) (lf 119858981978166) (lf 13624369291) (lf 13624369291)) (node (lf 139100906021021) (lf 990902975072010314) (lf 139100906021021) (lf 139100906021021)) (lf 16443613413) (lf 3539273)) (node (node (lf 5838921751) (lf 9150593976835685220424) (lf 5838921751) (lf 5838921751)) (node (lf 1663051) (lf 7231925398996240449556) (lf 1663051) (lf 1663051)) (lf 16846315731) (lf 3441021)) (node (node (lf 8117414157133615890572) (lf 1099000914021089292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 65426781003847) (lf 9002902918560800620594) (lf 65426781003847) (lf 65426781003847)) (lf 2072701) (lf 83567178874896)) (node (node (lf 133603213598867) (lf 107756703440952) (lf 133603213598867) (lf 133603213598867)) (node (lf 1567305453124927516) (lf 9003074068540780544074) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3293443) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 119857237147676) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 129757338239032) (lf 1499191) (lf 1499191)) (lf 1843423) (lf 3490079)) (node (node (lf 5301739535) (lf 138550948364346) (lf 5301739535) (lf 5301739535)) (node (lf 1630403) (lf 1062972122102333528) (lf 1630403) (lf 1630403)) (lf 7449960523) (lf 3178845)) (node (node (lf 119307280507029) (lf 123159932829786) (lf 119307280507029) (lf 119307280507029)) (node (lf 1810629) (lf 7305793440084505690132) (lf 1810629) (lf 1810629)) (lf 16712130791) (lf 1116999920173121560)) (node (node (lf 1826967) (lf 990896931314827284) (lf 1826967) (lf 1826967)) (node (lf 66526963769417) (lf 1062957271447273528) (lf 66526963769417) (lf 66526963769417)) (lf 1056891) (lf 13825064976))) (node (node (node (lf 13221666949) (lf 524334) (lf 13221666949) (lf 13221666949)) (node (lf 66524816023577) (lf 945863680263340100) (lf 66524816023577) (lf 66524816023577)) (lf 876645) (lf 3424567)) (node (node (lf 5570256915) (lf 16643981376) (lf 5570256915) (lf 5570256915)) (node (lf 98531217821732469624815622) (lf 666609714423037964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941739) (lf 3309923)) (node (node (lf 12550627475) (lf 1008926170815397978) (lf 12550627475) (lf 12550627475)) (node (lf 16040714443) (lf 129749620293670) (lf 16040714443) (lf 16040714443)) (lf 113643749955258445950812216) (lf 1116994973108994106)) (node (node (lf 15100813465) (lf 6980100134) (lf 15100813465) (lf 15100813465)) (node (lf 1117015867454570696) (lf 1062970465587003448) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2056431) (lf 7379517368183718068248))) (node (node (node (lf 1138699) (lf 117655261069358) (lf 1138699) (lf 1138699)) (node (lf 35738222026781) (lf 972886377539240006) (lf 35738222026781) (lf 35738222026781)) (lf 8929278100447367282850) (lf 3178821)) (node (node (lf 86321931657363) (lf 119860189937736) (lf 86321931657363) (lf 86321931657363)) (node (lf 57730333745223) (lf 846753702739410956) (lf 57730333745223) (lf 57730333745223)) (lf 1657395039200723048) (lf 3277173)) (node (node (lf 103914386186389) (lf 882782499154460684) (lf 103914386186389) (lf 103914386186389)) (node (lf 133605361377491) (lf 990889780730855474) (lf 133605361377491) (lf 133605361377491)) (lf 8255332411) (lf 16644595832)) (node (node (lf 12684976269) (lf 882803389875388466) (lf 12684976269) (lf 12684976269)) (node (lf 138003407790235) (lf 9003002003250161090620) (lf 138003407790235) (lf 138003407790235)) (lf 8657969217) (lf 117657945423896))) (node (node (node (lf 15944059559947) (lf 138550679928886) (lf 15944059559947) (lf 15944059559947)) (node (lf 516155) (lf 1062972121162809418) (lf 516155) (lf 516155)) (lf 1892455) (lf 3260747)) (node (node (lf 14429659287) (lf 119860592590926) (lf 14429659287) (lf 14429659287)) (node (lf 12175256455500754599946) (lf 801722104512135188) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8389599349) (lf 3383707)) (node (node (lf 221207) (lf 81370236256276) (lf 221207) (lf 221207)) (node (lf 119311441748119) (lf 9003001997752602951730) (lf 119311441748119) (lf 119311441748119)) (lf 68726792364093) (lf 85766202163216)) (node (node (lf 1089973376418857106) (lf 122608834625592) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101305051) (lf 1098997064119681112) (lf 15101305051) (lf 15101305051)) (lf 3244301) (lf 8264979100320919928860))))) (node (node (node (node (node (lf 90119) (lf 1116978477548437532) (lf 90119) (lf 90119)) (node (lf 417813) (lf 122609640030264) (lf 417813) (lf 417813)) (lf 139103053766813) (lf 3490065)) (node (node (lf 1206980094170578948) (lf 12482773050) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11806208975238779568160) (lf 115455701016658) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16577781959) (lf 3162451)) (node (node (lf 14429905047) (lf 8265105228598277226574) (lf 14429905047) (lf 14429905047)) (node (lf 15772278987) (lf 990873288056438804) (lf 15772278987) (lf 15772278987)) (lf 1135043461982863588) (lf 1335312)) (node (node (lf 1319067) (lf 1004410478975811604) (lf 1319067) (lf 1319067)) (node (lf 8191327264458147414166) (lf 945859281344233528) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105067245757) (lf 376848))) (node (node (node (lf 1409392645) (lf 8265105201110486532124) (lf 1409392645) (lf 1409392645)) (node (lf 1107989974220161174) (lf 1004410481660166204) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 70925010313249) (lf 3260709)) (node (node (lf 113259295359110) (lf 1117002666804314176) (lf 113259295359110) (lf 113259295359110)) (node (lf 1459205866317692932) (lf 1062970465587028060) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16040943819) (lf 3318163)) (node (node (lf 14563942553) (lf 136354475212896) (lf 14563942553) (lf 14563942553)) (node (lf 1941645) (lf 9002893894868871446548) (lf 1941645) (lf 1941645)) (lf 16577781975) (lf 1597486)) (node (node (lf 2214830097) (lf 1062954525352886292) (lf 2214830097) (lf 2214830097)) (node (lf 12691792317210438467608) (lf 972888576092618808) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1007711) (lf 1135024762163740688))) (node (node (node (lf 1171591) (lf 1117002666804314158) (lf 1171591) (lf 1171591)) (node (lf 103916399648939) (lf 1004423676336767044) (lf 103916399648939) (lf 103916399648939)) (lf 13060808272824844976194) (lf 3506491)) (node (node (lf 14161191059) (lf 1117012562409111616) (lf 14161191059) (lf 14161191059)) (node (lf 118210990497927) (lf 801717703244398604) (lf 118210990497927) (lf 118210990497927)) (lf 1957999) (lf 3244397)) (node (node (lf 1286173) (lf 1135043453861691504) (lf 1286173) (lf 1286173)) (node (lf 1695945) (lf 882798990016839722) (lf 1695945) (lf 1695945)) (lf 141303956283609) (lf 13826023502)) (node (node (lf 1324114368627269638) (lf 1004410480452206634) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1117015867454455960) (lf 7748515319844572790844) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2023615) (lf 102264782405656))) (node (node (node (lf 9597722763) (lf 900819985864589366) (lf 9597722763) (lf 9597722763)) (node (lf 4362575901) (lf 1062958370959122502) (lf 4362575901) (lf 4362575901)) (lf 860261) (lf 3342661)) (node (node (lf 83572884127876) (lf 8043744296414825070664) (lf 83572884127876) (lf 83572884127876)) (node (lf 14564270279) (lf 1098955282677825548) (lf 14564270279) (lf 14564270279)) (lf 7718199347) (lf 3449251)) (node (node (lf 121506572181645) (lf 972854491702034444) (lf 121506572181645) (lf 121506572181645)) (node (lf 981902380672499858) (lf 8117414167024857743410) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980599003) (lf 1117012567442522202)) (node (node (lf 1941645) (lf 972882534818578482) (lf 1941645) (lf 1941645)) (node (lf 9224371956382669815962) (lf 8117540277710028996676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304157634784) (lf 8265105198911463276568)))) (node (node (node (node (lf 1138821) (lf 8043681221830785957916) (lf 1138821) (lf 1138821)) (node (lf 4094107669) (lf 122610042732600) (lf 4094107669) (lf 4094107669)) (lf 16980353181) (lf 3490073)) (node (node (lf 10537246853) (lf 1116994970222854202) (lf 10537246853) (lf 10537246853)) (node (lf 11806492703664705568800) (lf 990910671653404760) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 66528037642313) (lf 3359063)) (node (node (lf 10330428900450345598996) (lf 1135020364117442638) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 129207314800843) (lf 7231970434992514236436) (lf 129207314800843) (lf 129207314800843)) (lf 138555110105316) (lf 878301993096364056)) (node (node (lf 1826977) (lf 909808494965243924) (lf 1826977) (lf 1826977)) (node (lf 1777753) (lf 1098981670956531768) (lf 1777753) (lf 1777753)) (lf 139104664395965) (lf 1116992771199516688))) (node (node (node (lf 4630683653) (lf 9298167905236374257692) (lf 4630683653) (lf 4630683653)) (node (lf 8120639543) (lf 972882535489667132) (lf 8120639543) (lf 8120639543)) (lf 12987084341976450662432) (lf 3162411)) (node (node (lf 149535729000462) (lf 1008919572671742016) (lf 149535729000462) (lf 149535729000462)) (node (lf 13490495621) (lf 1099000919389798492) (lf 13490495621) (lf 13490495621)) (lf 1941613) (lf 3473761)) (node (node (lf 3959660571) (lf 138555109113976) (lf 3959660571) (lf 3959660571)) (node (lf 1695823) (lf 9002920916466635718676) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 837769597188259894)) (node (node (lf 4362346521) (lf 122607492284454) (lf 4362346521) (lf 4362346521)) (node (lf 136903762043081) (lf 1098989367538040888) (lf 136903762043081) (lf 136903762043081)) (lf 115457138689183988937637950) (lf 1135030259721961488))) (node (node (node (lf 13355901063) (lf 1135020364117164078) (lf 13355901063) (lf 13355901063)) (node (lf 7010609527555859234970) (lf 1062957271447494724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1876163) (lf 3375425)) (node (node (lf 14161240211) (lf 136347495825472) (lf 14161240211) (lf 14161240211)) (node (lf 7896134315035445444742) (lf 909804095509299212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449731119) (lf 3375473)) (node (node (lf 33537050976269) (lf 666609717040283660) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728595) (lf 9002983978956046925866) (lf 1728595) (lf 1728595)) (lf 136905708437720) (lf 14362001475)) (node (node (lf 12550758539) (lf 990885382885965866) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357961242) (lf 7969885255928744820796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067569) (lf 83570400428056))) (node (node (node (lf 11476787339) (lf 100063074844726) (lf 11476787339) (lf 11476787339)) (node (lf 11658900736126696767516) (lf 972888583004946506) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 7852564549) (lf 3260743)) (node (node (lf 3691192343) (lf 8265123239698251857992) (lf 3691192343) (lf 3691192343)) (node (lf 1646789) (lf 7231889370199221420052) (lf 1646789) (lf 1646789)) (lf 16443662515) (lf 3219847)) (node (node (lf 8117414157133615939732) (lf 122604942589964) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1761367) (lf 882803390479368242) (lf 1761367) (lf 1761367)) (lf 16846250203) (lf 136352529055856)) (node (node (lf 3959873587) (lf 1062972119552196658) (lf 3959873587) (lf 3959873587)) (node (lf 68725718605853) (lf 8117540278809540624454) (lf 68725718605853) (lf 68725718605853)) (lf 3227907) (lf 1116976278525575192)))) (node (node (node (node (lf 1204359) (lf 113260167282716) (lf 1204359) (lf 1204359)) (node (lf 958525) (lf 14966128696) (lf 958525) (lf 958525)) (lf 778331) (lf 3522845)) (node (node (lf 1140973579) (lf 119859250413626) (lf 1140973579) (lf 1140973579)) (node (lf 614467) (lf 122610042863704) (lf 614467) (lf 614467)) (lf 1925227) (lf 3211609)) (node (node (lf 10330573028833030774806) (lf 14362214486) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1941707) (lf 8117414150532183326740) (lf 1941707) (lf 1941707)) (lf 8121147447) (lf 981891931351760920)) (node (node (lf 1826971) (lf 972882532805312532) (lf 1826971) (lf 1826971)) (node (lf 66526426882121) (lf 972885277557686328) (lf 66526426882121) (lf 66526426882121)) (lf 9445872513899808129212) (lf 136347495432208))) (node (node (node (lf 1613957) (lf 1135007169977434158) (lf 1613957) (lf 1613957)) (node (lf 4362543129) (lf 1004411581708681284) (lf 4362543129) (lf 4362543129)) (lf 17248821409) (lf 3424565)) (node (node (lf 5570207763) (lf 14630469696) (lf 5570207763) (lf 5570207763)) (node (lf 47834058006599) (lf 134155384815720) (lf 47834058006599) (lf 47834058006599)) (lf 1639378441600868452) (lf 3162467)) (node (node (lf 10537361547) (lf 9150593984532266614870) (lf 10537361547) (lf 10537361547)) (node (lf 12322920488879339945998) (lf 882803388063301670) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 66528305946681) (lf 1116999922186387510)) (node (node (lf 6510092321) (lf 122608834625574) (lf 6510092321) (lf 6510092321)) (node (lf 123709622395033) (lf 1062968266563715128) (lf 123709622395033) (lf 123709622395033)) (lf 2105567) (lf 8264843990133075312664))) (node (node (node (lf 1646725) (lf 917550) (lf 1646725) (lf 1646725)) (node (lf 9224227823600260169882) (lf 1099000917779185732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990891) (lf 3506497)) (node (node (lf 1946329107) (lf 7896134315027861192776) (lf 1946329107) (lf 1946329107)) (node (lf 1646665) (lf 76972793724940) (lf 1646665) (lf 1646665)) (lf 62129856946281) (lf 3482023)) (node (node (lf 85837127663781805736280084) (lf 122604942196748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12470512451469747699730) (lf 891810587452309554) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8389615707) (lf 15033983072)) (node (node (lf 1548459) (lf 122607492333618) (lf 1548459) (lf 1548459)) (node (lf 121510733439131) (lf 972880880585080892) (lf 121510733439131) (lf 121510733439131)) (lf 8658034785) (lf 8265042148516679974936))) (node (node (node (lf 13624500363) (lf 123157516910646) (lf 13624500363) (lf 13624500363)) (node (lf 16980091037) (lf 1004423676739420234) (lf 16980091037) (lf 16980091037)) (lf 15906676933) (lf 3162443)) (node (node (lf 10268893331) (lf 9298167929425630068808) (lf 10268893331) (lf 10268893331)) (node (lf 58829979639883) (lf 7305712375291212873748) (lf 58829979639883) (lf 58829979639883)) (lf 16846315699) (lf 3506557)) (node (node (lf 270359) (lf 122605478920212) (lf 270359) (lf 270359)) (node (lf 103367511432038939215151126) (lf 9002920932959310135346) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727329366109) (lf 10200743952)) (node (node (lf 837769598262853778) (lf 107758515421240) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839492374438441861148) (lf 990910672257384536) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3318163) (lf 8264961085922410414108)))) (node (node (node (node (lf 1597579) (lf 123155772080156) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407855638) (lf 134153237332024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827035) (lf 3522847)) (node (node (lf 5301723143) (lf 981886980865081402) (lf 5301723143) (lf 5301723143)) (node (lf 1663171) (lf 1098997069152944216) (lf 1663171) (lf 1663171)) (lf 8255266891) (lf 3244381)) (node (node (lf 14563877015) (lf 14630649946) (lf 14563877015) (lf 14563877015)) (node (lf 1941701) (lf 7969876226739257507860) (lf 1941701) (lf 1941701)) (lf 16712130775) (lf 1135014318682636312)) (node (node (lf 1564815) (lf 990873288258060308) (lf 1564815) (lf 1564815)) (node (lf 53332287234073) (lf 1098986069003108408) (lf 53332287234073) (lf 53332287234073)) (lf 1056887) (lf 1008919572671741968))) (node (node (node (lf 1105927) (lf 117653516058670) (lf 1105927) (lf 1105927)) (node (lf 1531963) (lf 1004418178778546244) (lf 1531963) (lf 1531963)) (lf 942181) (lf 3506487)) (node (node (lf 5570453523) (lf 16912449600) (lf 5570453523) (lf 5570453523)) (node (lf 98531217821735768159698950) (lf 6936642381429482881036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980484325) (lf 3342691)) (node (node (lf 14698111123) (lf 9150593986731289870426) (lf 14698111123) (lf 14698111123)) (node (lf 13893197967) (lf 882808885621522470) (lf 13893197967) (lf 13893197967)) (lf 113643491687329514818043960) (lf 1335360)) (node (node (lf 123156108116120) (lf 134155384815654) (lf 123156108116120) (lf 123156108116120)) (node (lf 1008925627905540248) (lf 1098999263142838328) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2056415) (lf 100065759117336))) (node (node (node (lf 1006739467) (lf 1135024762163740718) (lf 1006739467) (lf 1006739467)) (node (lf 68723839311931) (lf 990900776048754758) (lf 68723839311931) (lf 68723839311931)) (lf 1876069) (lf 3195205)) (node (node (lf 86321931657349) (lf 123158724870216) (lf 86321931657349) (lf 86321931657349)) (node (lf 57730333745221) (lf 7969876222341210996748) (lf 57730333745221) (lf 57730333745221)) (lf 1990771) (lf 3309941)) (node (node (lf 121506572230805) (lf 891789698409218060) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410953375891) (lf 97863514652722) (lf 120410953375891) (lf 120410953375891)) (lf 8255266875) (lf 16913031292)) (node (node (lf 15906349227) (lf 1004410480989077554) (lf 15906349227) (lf 15906349227)) (node (lf 9224371956933029675210) (lf 1062952873401057340) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8657838145) (lf 119856968712216))) (node (node (node (lf 15944059559941) (lf 963870383332311094) (lf 15944059559941) (lf 15944059559941)) (node (lf 516151) (lf 1098989367538212938) (lf 516151) (lf 516151)) (lf 7047274567) (lf 3293515)) (node (node (lf 12282159251) (lf 123159127523406) (lf 12282159251) (lf 12282159251)) (node (lf 12175328513094792527882) (lf 846758097833099284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13724936103172250681444) (lf 3441023)) (node (node (lf 778267) (lf 122605479067668) (lf 778267) (lf 778267)) (node (lf 119311441649815) (lf 1098976173398753330) (lf 119311441649815) (lf 119311441649815)) (lf 114852675792889672658419772) (lf 10469212176)) (node (node (lf 8929061901273685835922) (lf 111063492804664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103322218715) (lf 9003074076237361938520) (lf 139103322218715) (lf 139103322218715)) (lf 3293453) (lf 9150422815860589019164))))) (node (node (node (node (node (lf 155659) (lf 1134992876326354972) (lf 155659) (lf 155659)) (node (lf 958515) (lf 118753161895992) (lf 958515) (lf 958515)) (lf 16980386013) (lf 3522833)) (node (node (lf 1206980094371930116) (lf 963872580610555962) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11806492703664705601592) (lf 122609640210514) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 135255904018630) (lf 3227987)) (node (node (lf 7896026202252887867526) (lf 8265123242996786741326) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13893197963) (lf 81370840236052) (lf 13893197963) (lf 13893197963)) (lf 138555110105330) (lf 1597456)) (node (node (lf 1319063) (lf 891794096455729172) (lf 1319063) (lf 1319063)) (node (lf 9076798002144061571222) (lf 972880879511109688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224719037) (lf 7516569616))) (node (node (node (lf 106501) (lf 9150548916650155622428) (lf 106501) (lf 106501)) (node (lf 135252682399894) (lf 891816086688284732) (lf 135252682399894) (lf 135252682399894)) (lf 12987084341976450695256) (lf 3309861)) (node (node (lf 1224996691971784716) (lf 13825065024) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11953940559313576148996) (lf 1062972122370768988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040943787) (lf 3375457)) (node (node (lf 972865490711134356) (lf 138553498501216) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14832672909) (lf 7969885233938512265236) (lf 14832672909) (lf 14832672909)) (lf 16577781943) (lf 119859854393390)) (node (node (lf 4362346525) (lf 1062930883168428052) (lf 4362346525) (lf 4362346525)) (node (lf 12691900403601495359512) (lf 990902974870536248) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 974959) (lf 1008926169741606928))) (node (node (node (lf 1237127) (lf 1135017065582231598) (lf 1237127) (lf 1237127)) (node (lf 103916399648923) (lf 107759119622212) (lf 103916399648923) (lf 103916399648923)) (lf 1892581) (lf 3522875)) (node (node (lf 12013723795) (lf 123152819290176) (lf 12013723795) (lf 12013723795)) (node (lf 127008023109831) (lf 7231925394598193938444) (lf 127008023109831) (lf 127008023109831)) (lf 7584211051) (lf 3260781)) (node (node (lf 15944730714125) (lf 122605479125012) (lf 15944730714125) (lf 15944730714125)) (node (lf 1843407) (lf 972870983906426922) (lf 1843407) (lf 1843407)) (lf 1153058410315284696) (lf 963883583041880142)) (node (node (lf 1324114369164140550) (lf 891806191083634730) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1794139) (lf 7969876248729490063420) (lf 1794139) (lf 1794139)) (lf 9445859000902036996286) (lf 900803493190172696))) (node (node (node (lf 10403029131) (lf 12214337590) (lf 10403029131) (lf 10403029131)) (node (lf 8389140541) (lf 1062972120894373958) (lf 8389140541) (lf 8389140541)) (lf 7852630117) (lf 3162439)) (node (node (lf 85771907383428) (lf 8265105225299742343240) (lf 85771907383428) (lf 85771907383428)) (node (lf 1646791) (lf 9003074034455920082956) (lf 1646791) (lf 1646791)) (lf 16577896691) (lf 3506553)) (node (node (lf 121508719730837) (lf 990868890211549196) (lf 121508719730837) (lf 121508719730837)) (node (lf 1089988771729391762) (lf 9002857882564526833714) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16980598971) (lf 123158389456992)) (node (node (lf 129754989936780) (lf 1004421476105519154) (lf 129754989936780) (lf 129754989936780)) (node (lf 1810525) (lf 9002983993249698086980) (lf 1810525) (lf 1810525)) (lf 3162371) (lf 9150548914451132366872)))) (node (node (node (node (lf 1204357) (lf 8265042150715703230492) (lf 1204357) (lf 1204357)) (node (lf 466965) (lf 120959097602104) (lf 466965) (lf 466965)) (lf 1135030266232520860) (lf 3391773)) (node (node (lf 1155205) (lf 109963645616186) (lf 1155205) (lf 1155205)) (node (lf 1597507) (lf 1004423677678944344) (lf 1597507) (lf 1597507)) (lf 13282196226605860044900) (lf 3424599)) (node (node (lf 10330573015638421454868) (lf 9298276019115222040654) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8634058124478159274122) (lf 7305757411287486660628) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023543) (lf 107212584779800)) (node (node (lf 1269911) (lf 1004413777510744084) (lf 1269911) (lf 1269911)) (node (lf 53332287348809) (lf 891820483057057848) (lf 53332287348809) (lf 53332287348809)) (lf 9445872513900345131228) (lf 12482723856))) (node (node (node (lf 565253) (lf 1134992876326748188) (lf 565253) (lf 565253)) (node (lf 35737953558553) (lf 1004423675799896124) (lf 35737953558553) (lf 35737953558553)) (lf 15101305049) (lf 3309867)) (node (node (lf 149535729000460) (lf 113257214492736) (lf 149535729000460) (lf 149535729000460)) (node (lf 15369543813) (lf 129749620686943) (lf 15369543813) (lf 15369543813)) (lf 1639371844329750628) (lf 3490145)) (node (node (lf 6107144219) (lf 8265123247394833252438) (lf 6107144219) (lf 6107144219)) (node (lf 43435743043599) (lf 972858890352525332) (lf 43435743043599) (lf 43435743043599)) (lf 66528440295513) (lf 107214598045750)) (node (node (lf 6509830169) (lf 14965735462) (lf 6509830169) (lf 6509830169)) (node (lf 119311441666201) (lf 972892974139195448) (lf 119311441666201) (lf 119311441666201)) (lf 2105595) (lf 1135043453861691408))) (node (node (node (lf 1253511) (lf 14362001454) (lf 1253511) (lf 1253511)) (node (lf 9224227824150620029098) (lf 1062972120760156228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1876131) (lf 3408193)) (node (node (lf 14161436819) (lf 138546787516480) (lf 14161436819) (lf 14161436819)) (node (lf 8486430125394151096454) (lf 945832893065134092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943823) (lf 3408241)) (node (node (lf 51129237020685) (lf 1004384090159480844) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033618214931) (lf 9003074050948594499626) (lf 50033618214931) (lf 50033618214931)) (lf 140754200477912) (lf 14362894422)) (node (node (lf 15772115115) (lf 1004423674591936554) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825608357357895706) (lf 891816087292264508) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067553) (lf 1116976278525181976))) (node (node (node (lf 13624270987) (lf 1116992771199598646) (lf 13624270987) (lf 13624270987)) (node (lf 12685107357) (lf 972888576562495562) (lf 12685107357) (lf 12685107357)) (lf 958565) (lf 3293511)) (node (node (lf 5838675991) (lf 9150566955237920948296) (lf 5838675991) (lf 5838675991)) (node (lf 14564270277) (lf 9002776801278559600660) (lf 14564270277) (lf 14564270277)) (lf 16577880275) (lf 3391869)) (node (node (lf 8117414157133615939724) (lf 1062926485121916940) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48934106587207) (lf 8707746006181656166450) (lf 48934106587207) (lf 48934106587207)) (lf 16846250171) (lf 1135043458626453624)) (node (node (lf 7718002739) (lf 1099000916571226162) (lf 7718002739) (lf 7718002739)) (node (lf 68725987057693) (lf 9003074066341757288518) (lf 68725987057693) (lf 68725987057693)) (lf 3252619) (lf 10469359644)))) (node (node (node (node (lf 1597575) (lf 8265069172313467502620) (lf 1597575) (lf 1597575)) (node (lf 958485) (lf 129755190755384) (lf 958485) (lf 958485)) (lf 778327) (lf 3408159)) (node (node (lf 1140973575) (lf 123157785346106) (lf 1140973575) (lf 1140973575)) (node (lf 680003) (lf 1062968272133914712) (lf 680003) (lf 680003)) (lf 7315742795) (lf 3277145)) (node (node (lf 10330573028833030774804) (lf 136353804124246) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1663117) (lf 8707709960891962720276) (lf 1663117) (lf 1663117)) (lf 7986667575) (lf 1008913529116033048)) (node (node (lf 1237135) (lf 972858889748545556) (lf 1237135) (lf 1237135)) (node (lf 48934106505241) (lf 990899676335603768) (lf 48934106505241) (lf 48934106505241)) (lf 9335178535360133824700) (lf 963880277192015888))) (node (node (node (lf 10000375941) (lf 12482723886) (lf 10000375941) (lf 10000375941)) (node (lf 8120705081) (lf 909834883244310596) (lf 8120705081) (lf 8120705081)) (lf 9445746397716005191840) (lf 3359031)) (node (node (lf 5570224147) (lf 15033172032) (lf 5570224147) (lf 5570224147)) (node (lf 47834057990151) (lf 1099008059235991647) (lf 47834057990151) (lf 47834057990151)) (lf 16980484331) (lf 3228003)) (node (node (lf 12550643867) (lf 1117010363386036310) (lf 12550643867) (lf 12550643867)) (node (lf 12322920488879339913230) (lf 107756703383590) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 66527500640313) (lf 13087752250)) (node (node (lf 10805813401) (lf 111057050353702) (lf 10805813401) (lf 10805813401)) (node (lf 136904298930329) (lf 1098997064119550008) (lf 136904298930329) (lf 136904298930329)) (lf 2105535) (lf 10200924184))) (node (node (node (lf 1646745) (lf 16643981358) (lf 1646745) (lf 1646745)) (node (lf 1548349) (lf 909835982755938374) (lf 1548349) (lf 1548349)) (lf 1990851) (lf 3522881)) (node (node (lf 1946361877) (lf 8043708267617806041160) (lf 1946361877) (lf 1946361877)) (node (lf 48933166964805) (lf 1062926485121597452) (lf 48933166964805) (lf 48933166964805)) (lf 70926084186217) (lf 3506545)) (node (node (lf 85837127663781805736280076) (lf 846753702135431180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12470512453668770955282) (lf 945853783786061874) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8389615675) (lf 1335408)) (node (node (lf 1400973) (lf 1004406082942500914) (lf 1400973) (lf 1400973)) (node (lf 138003407855819) (lf 8707836083671761879100) (lf 138003407855819) (lf 138003407855819)) (lf 8658034753) (lf 9150485864056349065240))) (node (node (node (lf 7453250302387237781643) (lf 12214730806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138551150198940) (lf 111057654505546) (lf 138551150198940) (lf 138551150198940)) (lf 16443547845) (lf 3195211)) (node (node (lf 10268893319) (lf 1117002666804641864) (lf 10268893319) (lf 10268893319)) (node (lf 50033081278475) (lf 7748434233061047418900) (lf 50033081278475) (lf 50033081278475)) (lf 16309182643) (lf 3539325)) (node (node (lf 270351) (lf 1004396185324437524) (lf 270351) (lf 270351)) (node (lf 103367511432038939215052822) (lf 9002956961756329164850) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727329366077) (lf 1008889885857349648)) (node (node (lf 1089973376620322978) (lf 122608700391480) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1567320846287716380) (lf 9003002018643323879512) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3326211) (lf 837755296893321244)))) (node (node (node (node (lf 1597587) (lf 10469900316) (lf 1597587) (lf 1597587)) (node (lf 135801968418967) (lf 134155384815672) (lf 135801968418967) (lf 135801968418967)) (lf 1827031) (lf 3178789)) (node (node (lf 5301985295) (lf 9298167921729048674362) (lf 5301985295) (lf 5301985295)) (node (lf 1728707) (lf 1099000919121363032) (lf 1728707) (lf 1728707)) (lf 7181262891) (lf 3277149)) (node (node (lf 10805780629) (lf 136354072559706) (lf 10805780629) (lf 10805780629)) (node (lf 1613965) (lf 8117450179329202356244) (lf 1613965) (lf 1613965)) (lf 16712130743) (lf 13087506460)) (node (node (lf 1826959) (lf 1004423673115541524) (lf 1826959) (lf 1826959)) (node (lf 66526963769369) (lf 972886377069330488) (lf 66526963769369) (lf 66526963769369)) (lf 1056863) (lf 15033171984))) (node (node (node (lf 2617368583) (lf 7516717102) (lf 2617368583) (lf 2617368583)) (node (lf 33539064487979) (lf 972885278027612228) (lf 33539064487979) (lf 33539064487979)) (lf 876647) (lf 3522871)) (node (node (lf 10134659219) (lf 117655261069376) (lf 10134659219) (lf 10134659219)) (node (lf 118211393167559) (lf 7231790286609372577804) (lf 118211393167559) (lf 118211393167559)) (lf 16980484325) (lf 3211625)) (node (node (lf 12550627467) (lf 1135026961187209306) (lf 12550627467) (lf 12550627467)) (node (lf 16040714439) (lf 1099008059235991590) (lf 16040714439) (lf 16040714439)) (lf 113643749955258445145505848) (lf 1597504)) (node (node (lf 1400995) (lf 1004400584847409194) (lf 1400995) (lf 1400995)) (node (lf 1117015867454570648) (lf 129749620686904) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2056383) (lf 8264961083723387158552))) (node (node (node (lf 2885787659) (lf 1117015860944044078) (lf 2885787659) (lf 2885787659)) (node (lf 4094124061) (lf 1004423676470984774) (lf 4094124061) (lf 4094124061)) (lf 7315726437) (lf 3227973)) (node (node (lf 702645114753925252) (lf 13422690376) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1477229061188665412) (lf 7969885229540465754124) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 7852679251) (lf 3252619)) (node (node (lf 88521223348365) (lf 909804096918732812) (lf 88521223348365) (lf 88521223348365)) (node (lf 133605092909203) (lf 1062947375842525234) (lf 133605092909203) (lf 133605092909203)) (lf 8255135803) (lf 981902379597906006)) (node (node (lf 15906201741) (lf 891810589130145842) (lf 15906201741) (lf 15906201741)) (node (lf 8191345281055680184474) (lf 9003074060844199149628) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050873) (lf 123155503644696))) (node (node (node (lf 9887580933094851559428) (lf 8265123229802647207990) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 516143) (lf 1099000918181838922) (lf 516143) (lf 516143)) (lf 7047274535) (lf 3342667)) (node (node (lf 14429642899) (lf 13825343566) (lf 14429642899) (lf 14429642899)) (node (lf 12175328519691862294538) (lf 882786895388934164) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 139104933028083) (lf 3506559)) (node (node (lf 188431) (lf 1004406080929234964) (lf 188431) (lf 188431)) (node (lf 135804116164807) (lf 9003074055346641010738) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658288700) (lf 981870486713761808)) (node (node (lf 466995) (lf 111057050353720) (lf 466995) (lf 466995)) (node (lf 123709890977949) (lf 1098999263142936668) (lf 123709890977949) (lf 123709890977949)) (lf 3326221) (lf 9297996768450533867548))))))
set_option maxRecDepth 524288 in
private def p18907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10741ee430f853a0c3a286c1c10a19088e1418222844f0a0c1134363853e0d8a12ac28104a9093e140824e849b0a0412647c3837e1f0a0fac1c103e907e60e081f886d70a7c1b54365853e0d92168c29b05a10e2e20f838a8713107c1c44387883e0e1a110c28304410896141822483fb07040fe41f7838207da0fdc1c103f5074e0df81d285a70a6c16942cf85360b3a165c29b05950b3614d82cc86d30a7c1b44383883e0e0a1c2c41f070910de20d843687cb10741f243e1883a0f821efc41d07bd0f8e20e83e2875f0ebc6434c73853e31ca2fcc41f0bf115360e0854c865b0a0c19646ab8d56182e372860a8c2f185c0c14c8d805a0a9a282c4530a0918ee372863a991704dc0b442a785220a9a644c2830a3e03e41124429882617742144367853e0d9a643c0fb18f132160d3825b025a055230ac1a90d66055432c86149907159c127442d882610b2158c0350561320620f841b077531fe14180f904411b8e37286e298fb16c42dc858e86cf13dc1b34c7b826a02240b44c79883e1494161838886cf033c1b34c7788360ed40dd85e1086d094614082508c63192c3184c75818a0da2639c41d083e0d8a638c29f018a0d9a637c56704a131b624c847898d70a7c1b342538502094a634c2810ace094a633c13702dd31962318492874f0dbc1d341cb80be072a473c3a111cd318e1cc8393072e23ca630c33b061d317e2dc85af0a9d317607d8386984b0a5424f8c2518ad316e01482a898b30a0427484ed049d315e03181ca855311a4154467588d21264148805f005219d2331c6a50cc531562c6850698a71994304c64b0c1131460d98099189f1ab4301c6d50c0602b2367c4d90dde1bc43674c4d8ba20a22623c4130bb210aa61fc6c30bbe171a61dc29b0842107c1694c3988de11ac5f54b39819e0daa10ec27d043915de13c85768c671bec319460f8de2183a361c5630ac2116a357c565080a1652316c4cb09b518ae20981b50aee10ac2fac6550bd31ac43574577836a0a322a8c55f026209022a6c4f7019e07e20b9c4e708b6146c284417182e206140b94479888a1b0c25942bb8902010c15d401d803a2eca183c5510b62153210dc5ef0c45071e2ba84b2803b30fc5db844f089a112c2238a090aee004c00c805b060e110422184df09c22ebc5ac801d172a11e45d2807500d62d1c56880271876187c2f4862b0c5a072c11e8b3903fa086c0e38043173e0b8c168838106fe089a23cc577003a30e45ca445d8cce196a00ec2a1187e007423c4307860e2ed400ec45d0aee11d45ca801d0546198c2fa8627188e070a581c44d088e0b9c1674307895a15dc61f847918720c1a361c6c30dd61ad2183cba5167215dc0358ad1004e01d45a38499095a30fc23c801308ba1134223847f0386187c2f486b5088a0a4c5cf82e3060e0b3a2bbcc3f176e15dc5814c4b892e12ba581c44f089a085c1038b0316b200cc061802098930a4415446c5836e049a2bbc577004e2b4436281e1170d311e23a802f17291b1661f8215176d17be36f86c48aef30ec00a803d00922e7c6238b9508ea2ed430f85e90d6a18ac59c847d052630fc5db845d089e112c0e3821b0aee2d1c24c85ef0889311e31385f50cc60a4c22e82d9054d15de2bb84c1176915de61f8bb708ba12b42bb84788bdf13840fc8b588aef188c2f786c503aa2e1c18885770b322e9261fc477172a00bc22e8c3f0385007616a801c988b198c2fa8c418c4e070a61fc6270bea198c23b8b95005e310261dc45d038519d60e5862d0bd2196c154432d8a520414112401d803a2e9461f86630bea189c22e8c3a803b2ecc6228c410cb617a433a8291088e016c00e8013001a282450682d9173e0b3c168832d01420bf424f8497168e2ed40388473176e016407d81a1042e047c5814c4594122834014802d15a22c0c61ac0671869310e33a85e90c3e070a620c29108ba0aa261fc29108ba01ac5688029055130f633a86eb0cb530ee0358ad10052070a61cc475176a125c14a8477176e1174225805b003a006418d8bb10aea166436185e90cea0bfc1e383c906d22eba61bc6750dd6187a61ac013001a0194619805885470a441514c33823e04640d045f98a5204141c344b58cea1bac2fc44b18a7e183435886e681d315941f040e381d2003c071443b896a10ec2584599892e12ca05fc0c1017e06822cbc5970b5e1662607c1c1181d19be352866e984330843164c318b5a136c37c86fb0d9930be37586748ccf17a43334c2d8dd618b2613c57b09651afe24c8c268d1303ec0d045f18be21a222f5c5eb0d7d19a62f58668985719e436f868698530a641584c278d8612ca612c2fd0cfa18ba611c4b30cea308637586c2983f173426d4c1d8186039a33ec5f50cf9306e375862a983303140734c178d5a305636a8602982703fc081802081ef040407e802081eb03dc07a802090df159409c83e08f9f0264056428b84f20a2a3e1c06d03a5143606181f88a0f143422585068f731f0c3e78239045a1ee23e7c7c310de08ac3e747c3846e08a411a87c298230b441a282d2981f030c27681f8981b061c0c7816e981706240c8816e980f08545de4b6196c2301c10881ff16cd2d861058b60980f2d846034c098186008422b81fa96c308541018b60980f2d441038b8c980b00dc07342a585220a92601c1b50511) (ReplayFast.packedGroup 6 0x35e61758c289aef08fc4e045f78c7617da6bac5eb091d35ce019812305e201626b8c00b002a03926b7c58b0a152946140828314a2355c4ec4d6d8c52070a559c4ab00ea074a548c49f05f919b62f8866c943b106404f81829423284450e8a9d0a662a4250ec5370a6a2aca508ca09142214c450e4cdf99be05526b5c0611ad3189c2fe80849acf0dbc48b42b988fa0ae26b2c04905a1358e031849f05fd358603080849abf11dc17682b09abb012402c4d5b89d6140a6acc0cf09ee07f26abc4ed03ed355602f80849aa712640e545fb8bf6188a6a8c1651809353e23b82b09a9b0b6423e8c649a970de46384d49805e0a926a3c4e5017a0d526a2c0c501c9350e23b8d4185de0ac269fc4eb18e934f613386b09a7709ec2ab86b89a7306240c88d049a6f0974079851703da08a410e86b10c6e1932601c1b1180534d60178c45054534ce1af838a999b13d46664d31837603ec21b85b1071134be28983950a71333e04f8cce9a5b050c2b883e09937326c1464d2b825a155c1204d29880e178426182710b29349e2e783e9085534960dc84369a3f06cc2164c638c76190a308c6d30c2124d61f6892691cf239c5df85351801239e298853717811f961cc89128fab239c3f587d5072a1f92473cc6311ce24d23f3cd1f0fc51f4e3e9839d0fcd23ae26486b88faf04141c547d38fae23ac1cf87d28faf0e441c987d68fcf0e6c1c787e69a47144c29d40c9819a03240d04d21873a238268fc39b0fa122762ab8555113934760d682670ba208d41444d1b850204dc0d04d1982720c241f14cf781e633da68bccff16c1345601d80e498d309cc6344c99836a326265cc4011971344e09b8c6e8f1b08a43c64d1189da1422687c40b0372319a685cd0b027a07d2685c54d1a1607da686c0d703460552685c4f507c13426019805881fb03f41104d07812209bc6334d05812205a2681c1ed0aa134060f6824099ff030c0fa4cfd820a0e2267dc0fb071133e614f829d07bd33de28b821c840308042a84cf5861605041f14cf3802a037a678cc0901590cd619b833508fa331c17f412b8bfe199206ac0d5025517b633c85ec99df17ac32e4ced806603922b7c56f039e094a675c0330df60082674c60b0ca20a32653c565194d339e07c812699cb04e41ff816e99c7112422a850883e307340f84ce18d321aa266fc6130ca907c60f8802099bb04cc09a8020822b03b408a4cdb89d631c2634c13718d1336623b850899af16c42dc859499ab17fc3644cd383a6079a668c5210b8d333e2668334999b13c42e341e9899a07a2665c4930bd61882664c6550bd210b2663c67d0c3533160148084998715bc1294cc18aca0ff42ca4ca984d232a265fc099015532c61348cb08d13107c3444cbd81ba036c0104cbb8c961af265cc5650272329a65bc1b5192d309661284d88487176c1214c17982e10b265ac1bb086d03de07b82269967027c19b4cb1834e0fbc64b4caf8ae20f92095c12b02a9324e2648c92995b0264601c28b193602aa121cc9f189a1362098c1310abe090a0abc157180602aa655c0f9044d32a62e8828a866313241984ca786060f8a652c3031947050c2b883e2994317041c44c9f834e32762ed828a9937181432a4c998bba0a2a64bc5dd051632562fa842a9927026c19a4c918da6136a630c4c9056a0cda626c6570db13096608842c8c1b183432a4c118bd21b5a604c6810c011bc605686f109b5300e60a86108e0315541e646ff989e321a37ec6b90d4d1bee022804703411be60c186bc8de3181c36c46ef857e0e22376c09b01591bae06784f703f51b96005801501cd18ae14e8c60838f119c0e3427984f218aa36fc1c118111b560318c248d6309e462642a985220aa2146c279051907a613f81e886030a5418046a583621f3a215c41308550ae614982b885fb0a5417e468384f2300a144c27905110a1e13c8286850b09e41424659853630421aac29706a90af614982bc86a30a5c1a84359852e0d621a9c29706a50f3e20a83ce866b106419a46198cb2186232bc6590cad191e32c86468c7f196431f46078cb2181a0c1c6b10305184e35886128c971ac434146058d621812306c6b10c19002632580088c53192c31445ff8c9617fa2f9c6a50be51a8635286a08bfb1a942fe46d38daa1b4a31ac6e50c691a3e372868e8db71bc437746998de21a6235cc6fb0d711a3637d868c8d031bec34046418df6190231bc6fb0c6d1b2e36586da8d3f1b2c34f46978d961a5a324c6cb0c911a7636f869c8cf31b7c33c45fb8dbe17ea34ac6ed0d291ad637586b48bcf1bac2f346858dd61a122d6c7010b591af637f85ac8d771bf42d646b98df216b2222c6b908891ade35b84448d6b1ad4222461d8d7a111230dc6bb0889060e30d81828c3318740c145f78c32060a004c5f7001117ce2f980088bdb17b400445e78bce0022647c339061d090613d8240848709ec12143cd882a0f321bac41706e90dde20b837686671064199433188320cc219bc419066d0bee14a82fa85ff0a5417f42f9852a0be21abc29706ad109e2098426885306d42144c838502320a158c299056103a620e80e898bb107c62e4c6f850231ba63ac29f18e9321e0d98c468aef17742bb4c57893e315a59cc4f716712c0e0248b028aa309ec2a842bb85260aea437c40510dd0d0e210834287bb)) (q (ReplayFast.packedGroup 6 0x18414a80790b6a107c2e1841d05ea0cac55384970b9e151c5478531122e247c1a7836f0c3a00f400445cf8b6a170c175854919010bd617a831d14890bd66db8a8309be19d42308a7500c20a54624865b0cca17fc35a849f05ea273c20e84c303ba0214490826b145d0bd66db8a83052a107c21085cf05ea23e233ac47f137100f601e8a5e816f03644f58a31016e291401484630cea31222e7c34f0bce00f452f836f01762a3a01ec03d083e108417382cc8177106c20f812305e20ef205bc079065629240308db9016e0f2451e84630052312433285ff010a05140a983ed1456162c41140b7949201846dc80b7147a118c0148c490cca17fc50a8084816f01e41958a49031a065420e80b7017605bc5128153103502ee20e841f1222108447d847300c20a542c5850b004e114c27689dd12da02f43458009007a0adc61d8a34816f108420e88fb0836246c03c832b08e612b4524806109f206340ca841108c600a4624865b0cca198461786850bfe1a7c257896d088612741ab80b70176285440d83f700fe05bc2b985cf013606cc12b857d0a161bd427689490305285603c8a15065529265248a6314f50ba620f842105d1298e23984c30a1613b44f081ff1401292603c84ad065528c623b803b1b81285620d841d12360fbc261892093d736e403c818d032a267c4c7816b1326268e1e489a31352117c24b84af0cfe18a44e8c0270385268e4d1815303c625fa4d1c41d103525b61e48d8e8fcb13b43a6c0c303f519d601382f788ca3112095cd5502560aa206cca1501b2357c52440d981b20bdc178867481b30bdc33a8a151b722a1c20d841f152a0364489836f05ce298a06cca9501b216d420f85c307260e7c2a789168ceb0364084841b083e0ef446c88dd07262a5217bc0d90212106c20f82d515620ef454a4209873e1f9206cc67514f21d3424b82f7149237345518209150e0f240ed80d9156a137c1ab800700060bfc304cc3d0551076e24b86870be219e433082ff00020aa206cc0d913460bdc5248dcd15460824543867514f20f243a68469092e00bc154865b0cbe30bc34285ef05fe363c03189eb13a213b406181fb048a309c51840d985ee29246e68aa304122a1c33a8a7907921d3424b802d016a0aa432d8665185e182425782ff01b225b4031815113a2076c5184de1809230ea6e6c41b083a3734207814505ee2924191896d005219d453c80610e9a0aa46eec6650bfe02126e6c32312da15cc17b8a49005219d453c8dcd0e990bde18d8ddd150e0bdc55a874d095a19d453c85bd0b6a1074551858f0792377e2ba89209bbb107c20e836518e6003c2258dc185da30a217bcdc108ee0bdc6a08a949bb711dc01d8d7885ef0bdc1b78a631bb3107c2108dda956336cc16b8a628e9b1d344b6832515611d36558867514f21d3450a8321154636e454383c91bb2268c091841d0836246c17b85b50b862a541c8854f123d376e02482e30599376603c818d032a1074069814f02d60f2440d4dd788aa0daa33ac41f083a19d454384211bae0c3c00c83649baf19d4543845518e519d633a831712d9208e20d841d104624841f589268ceb374c18a807903ce009c18a8ab108d6374c4e8805f0cea051462080848ceb374c33a89d09ba7107421084ab80ea12ac1874675862a2ac46e98297093211ac62d86750cbe08f42f784b30ae609da6eac4ed03f5374e1888a489ba316342074dcf8ae6103a104cc73083e36dc4d184eb156a0d9c10489ea9b67107c2108db29b9b11a4624865f0bde16626e5c6cb09f9372620f841d1b69371e20f841d08420b2c166845100260c3a6e2c0c301c91d363a68a15956a084450a4dc3883610743ee87df07d61eca3a6ca150e9a082c10781ff1462268c4f58da589da030c6d24dbd89da142a3a6ca15041e038c4d141e9813e07a2174c2e91b610bde3a682f714920c6c3a6c41d083e244420d89130b7a16d40c68195154637141f58dc310321d3453c83c9150e31cc6db84eb02d60c942c7474d9546107c20e89110836244c1f588191b8a370c0c68195062e09d40b742f785ee0c4c53c42f787ce107420f89110836244c21088f90e9a0bdc48a84c906420c8c558896d18b600a433285ff1b7a176403f81a9182210aa6e2c41f083a0fa44884dc3883e2462629cc5301b11a561d286950cb937066dc8a869b7f176c26481b119220a326dec5d9190e304660884da992332443294dbb872a0e6c4894db7883e10746db4db989d631ca6dbc0c506c936d614f8b389b670b546d8c049059936be2f0840b1a4936b64118dab87d2206a6d4c5710286094a6d3c0c918d512be03084ae89c7138c2728240988317f46204da584de07ea6d1c56507b9368623281c2810301840404d9f878a14741de4d9d80c2125c17e47d78a521f5a611c061092e308c17e4d0f84e6343a0e6c1cd027e09326c2c4711b09366e01784711891366609183c49b2f17742154d958c5236426c9c6611891363e05e8d8e9b2311c401781c29b1f13941ab4d8d88e6142a374c6570dd135760188d5c9b17175c1464a5184c622124c0c1eb130211c42378a509b130a041418d569b0f003c00a8058930326046c2c02f1b07070c6c0c6270cc631224c0c1eb05020a0c67f8a51042e26026bfc499038d12be1e482fe8437086c2574d7d9ada1b226bdc5370925) (ReplayFast.packedGroup 6 0xa461488c5a8d071774341486f883a21ba42fc45908ae304c01082c5071120be05f80e6902314a467e47718a2a0872348c5690d211d8602682cc8d83063c0c3816a8d2304e41ad840307c11a2e252830e8ceb120c167466f8096068230ec09b0665186e30d8207040a2caa30dcaf5042e2dca30ccccd03f504460d681108c1b069c0d881ad0ee1173e34e86868b13200406b87c88af3217c04c87aa8ab307b410c45118136138632a86050159133e267845a84f3177413c44d58136132419b449d8bbe151a24dc1a902a9124616c8c8c88f723641c988dc888336b440e441185b2118c69a4365882202ec1b289bd042226ba1b2c19b0b8626bc11381ff06c9109633786268823083c4d740b7816e1b021e1c47b1bc211fc23e89b486cb303c4d64329806e039217bc4731add0a8e20f84211b6107be0f781ff0416275a0f7c9f10406275205dc00901b2253c05d89a908ca07bc1948d35130907be0f78329130902ee004894f084a0364004894f017607bc22040bb892202ec4d583c301b20d9423282950c36198c17b82a313090bde004831f129d02ee004894f01b202ec0f7841108ee261205dc49101b2119405d8477130a00bc17b82a68923125c24c898f1ba625da208c2d503de261401cc039185102ee05d8009129e03642088441863e2612212c317131d10462328365052e00bc153865b0d6a137432e85eb18ca14b428443c3883e107426f84e1132636d44bc40b981720a8a1bac1110c1a0a221a7c375105d03c60a98084817736e44c940b999de3192004c00901b202e407889a908ca02ec01381c30c4e198c1538311149d0ade00c80de81770b546e38a6705b602ec54d40f18012036407884650622261469a81ef9b660b644c440f181e2009c06c846503de31046aa41ef801203c424c802701b2119420d841d08420c4c18882b709660bf430f8627185a198c6a9823d06960b541538a45069e35fc1f683ef14aa1d843f286b503de27721bac93f07d6250a197c3ed05eb0fbc48d42b7804e11946be40f1801202e46e980d90622274c0138465138a360417e40b9862a002201ec0c301bd0026004803d017203c406c845f004e0bd40308497065e106c20e86270c4617f415b432f81b203c417ec02708be070a17ac02701b203c422f81c31b6e29ac313866305ea0c6c51c42f5852e316a15bc5ef010a12cc0a28dce81e3066c2e18a1b044e03c460781ff13d907160b3841b083a3742078ca1b04222ae205cc321001102de2328d6c813b009c6d0403d8012263c01e831b130a00a406c846305b20a9c19089a900c2197c2f7841b083a02740a2840f0ae6166204ec9850052036423182d91bba0a9a01ec989007a37644c2403d8012263c19089a9092e00244c7803d131203641b2802908c6312433182950c3615646d983650052118c6248663052a186c32d8c2f00c20bf432e85eb092225d41b289470822135426b865d0bd6196c60d84930a221af43258337013a027c0e2403d931206340ca8079007a05a418d898505d2012405b8c3b1356111c229858d0a1500f601e831b130900f606c80f113320184231802905ba0a9c32d8c2f05fe125c01e89a8816f03644cc82dd131216d42e1841d09f214c42a382e711dd00f64cc80d90b6a106c2e1841d081e16244d585470a62247a004c07901b206340ca80b70012267c4c7816b007a0bd405c80f185d2262205cc9ab133e261423080291892196c6178061071a0f0c17f849d09360bec14a841f083a0b6419780f101720bc447240b985b211840148c490cb60adc05c85e681e3267c03c818d032a05ac4d140b981e20d942308029189219742f586610d3e251c20f8411083a264c14f8b3912f202e41ba851318c90dd61ba86910d1e186435d814b084a0fca1e1c41f083a0f244c9829f1672081c4bc436588fe25d217ac9ab133e03642da841b0b860bd201ec9ab01b216d420d85c3007a0bd64cc85470a6207760ee892507d62082175c81107d623ca01ec461007a264c26f82eb06ca262423e82f486cb107c21082cb08f60bd6220831d092e26a201ec41f083a31cc1b2844b001e35e2004c0b7001200f417a85cf0b6a170c2a385bd0b6a106c20e891f124a0fa4496831d0b1d0bd600480b7007a0f0c6db85cf0836107c20e857905ea2a7a2bcc0d90b7a16d420e853115020f2418e858f1bbe2a6a1e1c0d914fe15e41e18533140115e62da85c30b9e151a1e1c0d90786173c53843c39b6e29ac1e188e105b6376452c43c3883e0b846b38a58807b02dc01e85b50836107c2e1812305e215241e144af813606cc60b80ac88830a5466384ae869f11fc4d9403d801202dc06c85b50b86151c01e8a3914aa290429881dd079236dc51e41dd883a247a01ec5c3016e16d42a3800901b20d3c01e85330a62283201ec1dd00790d3e06c834f08fe26f21a7c0d9153e170c2da8547007a14dc50f42f595160f2448d839112210776014846308361074220847f137a312448f89250cc20fa46e5403d807a29fc6db841d15160f2448f403d8052118c2de85b508361074624865b0cc21b2c01e891f124a0fa41f584fd125a208426e84e109be164c139874d13c500f62318291083e107414f8b39018a0dac26e84fd0aea15e410386b513da27844eb849f03ba26fa004c0b7004e2ab46db8a8309be036433a846114ea))) (q (q (ReplayFast.packedGroup 6 0x29fc11b85ac8d1f1e1c34783951231012e0dc840906920d1c21b85b70b5e16c434489b318ba27ac0258453014a33d463a45ad89f61b4453f85ac8da30a1c32886530dc61b4c3688bfb091a1f9a368c3951766213c26586d08dcf13ec5db82370b591b7e36f86d88dc3098413388848dbf04d40ad850701ba013c36f8b608db31b0409343b5812210240dc83b50bc2343c13a84c30b2a05bc2b1813519a51b5e0d8828a8bf7009c29ec9750bf635521dac3b507560edc1c68091081206e41a38d070f46095c347853d0e691b3645288450f321744352c1b1051618b632a86050d4914f61c683b707560ed434785cb09f61b642d68237050e19443718d23136a14f42878515091a32ac43e45ad8b5a1b5c370883c8b5b172c37388bf1152221c24684cb0832155c31685ad0d9a21a469d850f19551b9e13f85cb082e144c37088af1116133415a85571976273a36cc38d076e0eac1da868f114613ec2e58237050e19443718d2311b11a3e347878711c61b6448688cf127226f426685d7046e1b9a36cc5d309961b4436c86570f4a22c411b82868f4b12341bb87a5118208dc6df47a3824605c23c3c8a10f5e2344487894504b21ba60d885db0dd11cd649488bb0f4624042e681b10dd3144414546e1891a172c1bb88831072132c37046d7907e1e1c374885a8da3174c39a468f90c2218c423884d10ba0dde26485d3091a136c36886d70d1e0dda613cc9b015514e6246853886ef192c1bb436389d60d8a29cc53909b5309613a8a958986165a0bdc6510c9a18ec320817b04391ff63fe8a94935724ec4a183ed105514e64d585388ef706ac3bd4a15846628524e7c4cd196525d623589d0820b14a4082494781fe25d2418c56d128d09ce1398d128ceb01244e7433f867e19d2087c1af021d082610488311249306e46e88e10722236260bc8b710020fac45a4bf788ea0ac25f4c69d0cbd2ece1ca89149673327462684d89523018c5484b2f88ca30024ebc46508d611c45f4479589ee1e521ccc9d707312a1e2ed8c91193d1f9e2eb8a870a751cd624684da87331f441cc88e0846308c439a449b825e0fac24d470d8fce1c343ef4b2b8bb60a32387c4711a6908c6118823b0e1d2c9e6648576957317646124a6b917629ac3e44a71836a227e2ee842d0bea3262418c91707261f8a104c20914e21f7a26cc5db09b11ff63fe825d04d21fea3fec89f04b620b239ac7350e351dc63b8825d04d21ff23b8c83104b62282323c6350ab118fe0c7819700ee03d22d6c27b0a2a08b40f685ad0c7e191c3b8817b82f60902373c2b5072a348c3738cb2956b061c21b4ab198f2116a403c25f04c2201a425c09b0132212a556ca59144a1422374c4fb0b9606c411b8d3d0dd2348a551c3ab024d1dee0d681a30ef52a7e57e820516a12a6e0da842c8f2b033c1b4478d87fa163a3bcc7790f2a08e43b94779846a08dc3bc47898f1a1e243ca478d846e1e32240c0430901261601880588dc3105c370470d82121f9c4c283a111b908c638782310e191d065cf8bb305b22e5239ac741045e1cd2370c51309f634ec3708d2e952b200c444826311952a3e06280e0951713b40fc46d5847e1b52462c3eb11892a1e289851510f92a063dc801c87330e6446c49d793ae0e5c1d0891693af275c3f144a7894e074a46dc3eb11b529ee24182ca944b111c53d47d5944a1f8a3e9c7d30fa91ffe12c826504ce1ffa53fc8b311760e544514827871e209a53dc44909a51fc613282590fe129e60338065034127ae02582ce86ef144c15a89eb06ed24de0f68cf691ef29e449b838f11ed29e61cd839111d129c61c887da930b26144924a6b873e22da533c53317ed1cbe06b87f28e1f1c3c119872e94c7030c6a84429846e10a252cc45308aa134a355c2e5071513460e08222899f1344267410f8d56043a1bac235035a0dd252ac40f06550dd606b826506e9293e2d985c10772153a081c3870706040c1674a49853e0a6c1c1454189d6142229ec5410b3a14f2520c13902d528f60d4877a947310041f14a1d871228741c14a358c760872517c019002a0292515c0d7103d185630a842a944b035c4104a1d81fe0da250dcb1d164e0b645974a1581da1dc2500c3e307ba04f463549ed8bba325434149eb82fe0cda214c2650851120624082bc820b041411349e384e616524dcc0cb13711ac60d382690d61278634c864e82eb009c6208000822f30dc17f4113822e05d40894789845a1e224eec929117208c443b48cd8f9a08e446649d7872a1f6a4e9c03500b1273e023838a938b10042c749bf937e24a2258c515096204524dfc7e1073e248a4dec4fb12550df6026837d05a126e612381fa8fcf26143f349b58b9613ec29d46f98a2a03b437c46e78c961b9a043c1b5010d26a600689a893670eac67d49af856a0dda4d6c0bf01bd10a621485f50d05021e2ee8cc90d05020e2998bfc8003021c000808293571b8c36849a9802601624d1c049059d18ae6dc8da6894b1294315485f8a42217a078c05f01e1267e0168c48822b06ac08a4999836232b2248c4630921264e0148c48931f11a42cc498984fe287249ac3eb126926161cf8d2092f306c465f49778366325a080c101044d25d62908d3292db0eac698494f84c634aa4a4c5671a51251e2018d18927f069c654491f83723392479c401194d) (ReplayFast.packedGroup 6 0xa7c5bc8d8517c22f8c1e4829d053e1d4453a8cf914820f743ae81850b5e10dc5364b7995ba0a6414d8be517da0b645fa4add97a22de413a8457089a142c56e4b79803e004407387430e3e2de402b871296f30a6406b870f16392d360f0832a95bb115c00f8299053a2edc10881ff16f22fc45f381fb1a9208f4122865b15ba2d325dbc457003e0a6414e8b59172a07ec6a4823d048a196c6168bd696b32d641038bb697af2e9462b8b4697a30a645fc8bc71a92197c2f78bd9053a2f4414c8bc708ae11342858573131e130c5eb4bd997b208445c34bf984161c3c593c29917292b7e3878be495bb30b462b4ab39b0225d2161c01f00220b0a558c5e319692a9e265872a953b16e42d7854a952f15242dc8590879b100453a437186e20f3253fc0fb14fd2a0e1de8d9f07151d1e14d829f0826105c20c87490e221d1c1d58a5e94ff0a6c14f83ab070929ee53d87690bb21db253dc5d30baa1d9a53ac29d053e368a536c71f07de1d5252fc0fb0709292e28e8a48876b06ec1da4a4581220caa520c13919f1131614d829d098a13241a18744945b02643924a21873e0e4c510875b0a3a1d3a510c38d072629243a74a0d8e621f5c3a74a099baa1bac06580e893db06dc68d49eb836e29024f4c5450bc924362e383d7121927961378c8a93b3089c294c4850a52359230ac1a907d618524e4c5df077a153a4e0c073061d26d6242851d1ac9243e239890e9367130425d845a8f83177c2a7435f86be08ac3e0486d8b8216cc2a747cd89fe140422d408381062fe23e0c2290f990d7e3e0823510d90b0e0b380e681ff0a6c16180ff070e0d7c22d42b781120ada4cac0fb0a3a0ec41c3498183520fac21543d187a21e524b4c26103da340c6318cf692c711fc6bd490d89de0da2474c51f195517de07685f71429096e12d8c9e909b12cc6108c56900f112422a850a80bf21345168963100e009c47489c900be35a44868975152d23a642681d51459201e4268a2d11d22134516880712c707844b1480788d60a044268a2d028a09dc403857312b312cc4a2c8870d91201e1408499092e27245598a6c8fef1ffc40387f6927302440b7490d83c62432487c4eb0a152436516884d909a080c4f248e983c62a5a426c2810506362454e821719fe26522fdc41f19a1091e12381fc82ef11c44c940af80662132054c0a902ee02ba29fc5d30ca2194c37186d30bf614fa471c09b19e213521e7c42b19c20f3a2d0c5a1048123661848a008d5f111c229850a880b04e420286af03ca05ba46ac51f0a9d233e1ce842c9183132c2ec8c110d9917ce3ca87d689f711c42328b98843308dc13384fb0431179e2f985e7040628822f3c5e703aa07840f189c112b2292c3bbcd53185a187c4ba45e78be60a042f38959040628840ea81e31382292c23589750c4e188c2fe85ef0eee09dc2b982a28eef07544e08027028a35522f3c1d703c2179a2f9c98113b1179e6bb8a20843711ac10d897486cb02fc019882f01ca057461941ad835a06c43bb42a3893212ca149c05f0bcd02ce1498a45063e02ca149c471005e03640e186270cc60a9c16a82d90546297a059c8c1148a02cc1888a748167230452280b308d60c7455340b392d201844608a45004e070c3138dd914be0a4c00480b30be6010c1b248c192d2009c2388d82816702d405989e91b922a0a1abc4df06ad191e0dd81268beb191c32144b18d9a17d459543838a3a0e0a0a0c141096122be457857c917f2fa41f944a38ad2128c1f1430d8ad2116c18683e29163050c2b88250915f1bdc32b828a8ddf14741d686ee89470a7423984a2896304f40104233846612c2454c033151d22960a18cae8adb1054209891a8ad315a42b6845a914300ec61448918832105447d42b7801a0ada445c419082623f2251c4a308b50c0633482b880c7106420a8063093e0c0215fc419082a105c209892f057e241a42dc86310b60fc2443c62912e9220e019812300b1218620c841510c121f620a841709be0d422e7c415082e137c1f885cf06a10fc620a84130aea0fc2434c6850d25218e20c8415092e0be215cc419082e0ae2430c06105f5217620a8417016a0d4a42dcc2f0d3521360628020908f0a641558ab0908b103461242ff892e0bfa421c3b10b9120fe0da89ec907b13fc28084ce90730a0c28f85c689630e8425847e78a3a15223d7cadd15be0b6457047a58a4a0e22279c75d09f61d6a277c4f309de171a3d1c5210b8e13cc1c5479989d2139c2e347978ace09523c3ca0d1412068239ac5dd036a2c9a378c51b0a32116a08ac1b1045e33a408a46d183621b42373c1b10136176c26486f08dbf0f9c13c46d1993602b224ec5650ac216e41d6849d0a02287416186c28d9b176468f468f8bbe163a2fdc5a709b5172628e83888207111c2258103143a0da400a82ce8b5b0b2c53d852f890a171a266c47518510ed62f183b7086d0a1e0d88b38809706e42048091076a1b646838349068e10dc2f185c91b5e051428386df02de095c0ea81e3009616b447186cd09f60a1c5718b4d0bf62ff2143ca7f046e0a1c326868f11aa1e5c44888430832133469d852f1b7e23a2347c4170a26234c4478841099a34ea2d6c409076a36bc0dc84370bc60d1c1a48d07012217242d886df02de095c36c804b0d1e141c08c82270b5a1b9c39a45ad8e6a)) (q (ReplayFast.packedGroup 6 0x26ba088c393022112262a185450b8d11e647a880f07da23b222bc47f08ca124a214c51b090d109e01680b518a60a9a1e6c3ef04f109560ea825486ef06a40d381a50f250a6600881970142028c0578126813f1444595401f88da0a9a00bc3b706ed004600f87af013e005c008829907660edc02c42998eaa1cfc14c801f0e690a6600f82990e7e06d4105889e8533007c3d7809f05320edc3aa429985321c4a1bbc40715610a7e1a1834a853b01e40f3429b8fae0ef214cc2350e7d0a3e2f183b30a9d09fe28f8226813f027c147809f079a09fc14c87510e3e0fac3aa429984fe1d6c00f871f0eaa10a439f428f881a0a6213fc27f14fe0d2414d829f0fae1c4c245874284ff09fc1a3874484ff1d6c00f83490eb21d0c1bb874e813f027c3ad829d053e0a3c39b875d114a172c3a884150aaa09fc213874509e61222213c75d053e0a7404f8737114a1d442aa875b0b96109c13f829f053a027c39b88a50ea21054147875b06921d6423c8742884f09fc3ae829f053a027c39b88a50ea2155420a875b0b960a3c00f875507d2109c3538a150d7109fe13f8724884f1754213427b8fae0eea04fc09f098a09ea04fc09f0e3d09ee3ad84570b96155c13d828f0eaa104c279c01f0e4a1c1c3ac86cd09961bf2262c04b0692143a04fc09f0eba051413d875b05360a7414f85570b9613cc1f38a6d07da1d4414787070eb233e41ee8347031e06442dc8745145a13141c584190d7a1d3c1a4864b18c21d0a279c2630eb6172c2ab809f003e0a3c279857f0de61b8c29d82370e7d12261a3875488af1d7404fc3cd04f61d6c04f8751082a157c22b8349051e1d0c24487588a1f005c008805889171d6c38387590e62174c246823285330a6414e84c3148912262e984798992123461844578e8a0d1c04f428f8eb60a6c14f850e813f1d6453d857304f61d6c00f828f08ae1d8c04f84130e4e1c2426581b30d9a23043538ab90912122c35c855b0aba11e222bc75514f6115c383450f8a26145450644578abe105413d875b003e1b34353850f0a26115a287c01f0d9a1a9c20a875b05360a7c3a787d70e62145422bc6b909961c9204fc29b053e144c28a809e889b035c24d427d95d6081c577411181de0442118c1b3189d027e3af87d70e65007e1c6809f14be09f41c6829b053e027c1c28187003e29242d8843714be186c38b409f871a007c118844d1562027a226c74f089a0d2404fc09f0ea90b0e51a864284631d3c11882c2889b1d0c1ca875a881306dc0b483a7831e049a1b8c3a706de02f4272886906a909f65108712813f09f402b809f0e9d09f621182c30e9d03ce2e886d0803f007c226409f871e1d0a00fc349013e08c400f840703d61d0c1ca83e70eb61d7420483fb19121c7c3a88731068e04bc2aa827d01e61c1c3ac8745034a173404d84c906e108c61a48713072e1d0a04fc38d0e9e292c52f809f0c7a1c2c118409f85360e3452485c1053a0a7c1c281970686063c2dc83e50c7209f42878a5f1496115c30b869914f6027c3b487650ede1db455384130aaa1af42f48980813f068c14d829d068609f41cf87630e921d9c3b58415025e13242aa86f9013e1ca234cc7170e361c5438887470e3a17542aa89810e3223ac3534617871a297c389838d14960d2430b4457880e115a31ec7130c3728843aa46178e860e843ad4457871a297c3898457073e1d5222bc38d14961d6a161c75507261c4a00fc01f058611361f387550e7e06d43ac8c470d5a305439287cf0e0d0b0e204871e84631024390401f84621d3c30b863d0586051400f801105360a7c203844d01ce186c38980d7161e0dbc589444d88ae1134285463d87ce2c9c30bc2650e7d185609786148bef337c36b4371882a060c30b86bd0d320dc2118c38d05360a7414f87d714920e145258a5f0a1e16e42e080eb031e065c1f28343046218e410e863d0bee1c6c3b2874b0d761c840d1812f13121caa35dc38d1496297c38d8a2108121da22fbc38d1492143c14d829f0fae292c52f8385046203ac31c821d0c7609f42fb829b071a0a7c1c28197053a29242e08343031e16e41f2850f0ea21d143ae84150aaa172c35d8a1589921d62385c38d14be2854204870a942b0e845bb463985360a7c3eb87308bef0e3414d829f070a063c14e8a490b720f9452f8a4b0fae1cc43ad87130ea209f451084150eaa36bc38f8707034604bc51685f685870f9c1c6829b053a0a7c12b82c30fae29241c28a4b14be16e40c783e50c721cc43ad87130ea22854510863d0eaa184c6d7871f025e343231cc7310eb61c4c3a8875d09e628542aa85cb0afe1b6c31c42c384ae115c00f844d05861d3c56e850b176e1c4c57b8b7903f12bde57b821716d5186e1c68457003e0a6c0dd8ce7069207e43a18b6905ae186a5dbc74f14420e5c3aa8b7786921d0a56ec3e7080e1d5412b8add0e0d2dce2aa85d10afd2dae14d829f16ee0dbc5b94af785360a7c57b836f15e92da614c829b053e2dac1b78b6894bf0a6c14f8a5e96f30f9c1c680f9024e06ec593c7070eaa2b764bb873e94eb147c1114a41979a0b645ea47af94ea2b7401784711482070c313866302ee0a6414d83230f5d0d6620b841506b129d614c8a7517ce08445934a758532290453a8b1d041e2e5253ac457003e1134008850b081a039a520c299053a) (q (ReplayFast.packedGroup 6 0x7122b5c72d1611095612a87ca845f1e443ba822f0f151286250856b08b517ee2fd852508b51c4e38988c88107239c041473b877a177c3f34739819231aa39bcad10a622b52399c925125a0fbc41045278a5e0b3a291c5270a46116a398c14107c5043e08781ae8e5b08145af472b97020b745c34729836e05a2393c72717920b6c5e1472785ae0b745e7472591ba236c4044121823604840d045918bbe16422d7c5b90b5e1522390c1b70d111c7e5c6821715f907ce0f9845a8e3b18e4169471b823a04940d047198c7a068238bc0c300411c563ba80d70ef91b1607a86c48e2708b443543e182820f82237c46b08de2cca385c02718821c2a388c54307091c2e01380808e131a5c1d14117892e045a35bc07300de107220dc41b03f10f6e1ed84a989520c3a26fc57b0875111624c884c832b119c24b82950792137c35b84450cf217c40ca430b82820c2c03b470787de0fa4406413f827e1bee09d80208a33152c28c81f88db30e7439a4683850603e40d0466d8a3e0ee43e043d581420d2a122c2450dd50f4e2f083fd086d0dfe1bf83d307aa0714004833e8c87178420384368c3306ec07d8aa28bab006407245d3883e05640d0404d80e20682004c009009914be004852e8913002424445c7801224322e1c00913d90d9600483648b7b00243d145b5801218622d6c00914f113be00484ee8a2f00243cc4427801216b2210c0091071107e004882e883b0024619441b80123332064c00901910f0e00485d4865f002437d42d38012174a15dc009186902fe00480be838b00242e341a1801206820cdc1b70db103660048159135902ee1c789168173114c28440b381860ba2004c0bb01b2287c0e289d5017202cc10b897d0012030c6a8895481b302ec0e289d5017202cc0cd841f0b86108427680d9044e303c0fc8015057616346de844708ee0b4c4fb841113f5071610182050389067e16d819e838b02ec19781c512f90d5e0058cf2838b081c05c80b3038a02ec50f432f817627c20f7c03300ae00f205dc1ef041e02ea174c03301cd07be2e1819b044e07bc0ff80b90166034c004821112e6298c4f741ef817202cc60781c503dd0aee15d897d041625fa15dc20f042627c20cfc36f033e19b46a34255845621aa06fc03301bd089612a827683bb375c187419f86de0aea0cac2ff000e0d5a0c6c7830efe0fa43c0417b88c6267a05cc5c30336089c0c680b9083610740bd8229182d06360bd841b083a05463f9887307d621d205cc18d01b20f0c2de841b083e27dc2318151077e0ef429682d50171054608480d90b7a27dc231832f1b7228140c682e9024627ec05d82d9084e05440a789f103c225520c6c5b503ba089419785c30336089c0cf818d032a1e1c28b8643024e303c0ff89e68a2f16d40ee817b0836107428b42258836107c1048057044916d62da85c30a9d07760bd841b03b9190e0bd8dc28b7b357c19745178476305a197c5b50b7a0f9c19785170b1d0cbe0bd832f1045145e0bd832f0986208a197c17b083610741978dab10390cbe20d841d065d089620d841f1b76306a10cc395122505ee28b83e70836107c0c6841d02f6246c4888d0704ea225445a8921036a34dc439819b0b86089a0bdc51704ae0f9c0cd85b50836107c0c681950b860864321870712320244683816b113622f42af81b50bba05ec43d8683046e089449687e50a960e345384683917a107c48c85dd0abe06d40bd887b0336170c341864d0c8215440f582248e0f09d428b464384ea249a10cc51704ae0f9c20d841f031a06541f489130122341c0b58897116e034c383896910ea066c20d85c3044a07ac2a886430c8218d432682191a3a249447487de8e0f106c0cd85c30452089c43a451787ce06340ca893882f7145c11481ed02f60a22382c09102e11c0e25b84bd0c710e7e3db839f10ad1c0656c8207158919be33787568dff085c57846fd8aca2712337c73d0e461c140df82570cdd1be63168c9c8de714742a546f18bb61b42361c0990d751ac61f686b08d7f06cc04c8cf08d7b358c61786be8cdf176c35242a3928a0a8a026c04d0cdd17d62fa8d028147028c01046b1825e1c044f086b08d7706cc37f46998b8216cc2a4468d80763512297c4830a5d004600887cc8c7f00444d940af802202ba251c01109450c36008830c8ad300442b441418022050231ec01119b91276008849c8c73004437840f7802203da315c0111079186e008863e83e300440f844cf8022133a30bc011197917560088cea8ba7004461f4173802205ca2e6c0110d8503d600880f48a87004460940218022008222dc01108b50876328864d0c76190410e41c78886071a262c5d1098906be0d788ce896306d4258453b8bba2a6a123c0cb048d13662b28a38899711b44c941ad836a06b214ec4eb0c5506fe382873d0eae06c429d873d04b21cf40e081bf0a86320c39187030e7206c4265829d165608dc11484d88b9708ec1cf87348b4f1784660453b993a14ec39145a189962ce22aac1a9188d14ee265829c89b31cb429d873a853b194c36986550c0a1c8c0df84d9053a25e22a1c4590382113c2858b608a77070453a429d895a0a7228ac0fb1085144e12b8c028a1f026c368409f8362027a279c1b11655131612e86d689171bdc32b893e843b168410e4337856a1a0434683370b4e) (ReplayFast.packedGroup 6 0x9d42ca851f05061f5c13f818f030e065c0b447658fc61d943b3486585aa1c3a139c4c3012209d43d18845007609d4048840d18160a346ed8272851b13b42e18dc484e709d4139828d04ea335c3e0428d99c601c20d6c1ad05192136206859480e305c40f3807103a606dc2ea440b8ace278a09ac1350816101613a8704826b04d418a840490870d1c2554405826a09d46d784330bc2102c2028595062e158c0b783471381202e5f48c488eab0284090413581221d5413a8daf0866102c687816f026a130c421475584ea36bc20587550122202a3aacdaf076e10cc2058d7104ea07943aa48438b2e338c66948298b5e163a413c69f0046364a409c0271ad62742405c5971bb60caa301c033024d14c62a68d2d1a15041e210810689e714c4279417f8d5a05fc301452b8a56141a19bc09b0dda0cdc30044d189a2088c276845a8bcf36142f348059b0a2e523d8c0590cea0e641e0805e8f4710340b846ab858e0e22068c19101a10efe1e286ab077d1ce6342835286f70dec39c46fb88d62562285c3070f82142a168c52f05a10d866d483608b23159c2c845f380c20bfa196c5f3065915c62388c38894311dc45043e5837e12821ddc10511d20eea05cc447017108662b8821887b3159450042199a5a0c4c1f241dd84320e2a066c0cd00e60f640ee44fd8a6e299a230c46109f914c6246853e89fb14c427e439591e224cc1ca894085d70bac1cd83910df50bae3d182eb07d6209a3d1c8ef071e24c238ec8c510091bee40583eb11c903460cb80d10141106e414841a814b0194052460d8c1a1ec2126c413082e1064482419f83c6067a0e6c24d039a1bea25cc4b90e391c7e5b281ff1711151e426820b0e3d067e18e819f1026210a0cfc66f10860bc43d1886d0a8e076416a8d8d121e13b462c82e70dc21c3c0cf47cb84161f2a3a6c1f30e9a2d8206cc19301b10d8668b81f2827b04f41b043db80e60f6a38bc1c10e2d03fe22580fe82af06940ab42a388d60a8a087c39d021d174e01b85d281b3061406c44a388e6128a2aacc510aa9210e02b88428b971f6447e85cb1201210e02a81f31b8a2d8231ec63d02dd170e3a6850d01f2170a38fc21117b507ce42181f30e3d08662d8821890bf06cc51e484d980e2e22250c4a104a5210e107820b04222c6241ec223044216c455a413b83f204ec0fb47618ec22e9241ccbbd176214c45dc4711818a1c42393c72714822f1a417c16102b60cba414c28103e9120e02482e7067d0d962418d6482d30d940b44823886e061c2e4442d868e0b320d4c1a908591cf6372841f0e7a039a038c16f18ce01c2410c089011a00820c4c88504be2002051c191031205a2050c0a10145204e26185068bab00342ea480f8e1e2f2a406c3b307520b32370c6e1117a096444d47ff81f60e1c2d887fe901304e41ef429f862a0a7a3ffc5b90b8217ea05dc0bb1835067e5e38b3d17862f245b1819f178908662dc85c10b8a17ea05dc0bb043108b61168237045221e2116c867045a22ea3fbc5350a6e2b923f5c8310d22116a30ac5dd0c291c4e3898229046e22023f3c52319550136036804c8fc71f8c11b87c88f9f005405280e48f8f146c3e747638ec61f1c115886485830b0416383bc8fa3174445747cb842a2e7211dc8e10fa208ec451423984721f9c3e54239847208d446447e7846e1faa3ebc08d011203da3b8cb53040e2e72131c77104c51d865d48531175914ae2c2852b03890b2e08282cb0ec2121411347cf8a3a0b423e6c46308d22efa384c6610a621c2239bc73715b11e961f687a684c71e94446826311a109f613e8205042e2d0a3dfc7ff0fee294445e47bb875a20423d7c3ad0b91151e25c85468f4b1dc44024757831e1d5a3afc1fb14b216d2072c0c70ebd02fe05f80e48f4717142db854e8f33178c2f085068f27178c46a47418b8a16dc2a4472d8e5a1d023c5cb07040a2d723c3c4651996070a383ca8b09da032c063870703ed1e0e3e880d710110046008840e8d17142c52c851688f711ec3e8445789521a2c21040b7816e115a169c50105a516f665085bc8e5b1cb45cc82d717411cb616d82dd171d00ae017802a8b27177c2c945bb85061cb22a3c4bf0a8d00ae013802b157d151e2ef8546890f16e42dd84868eaf061c0b4434f88460d3a14cc189053104ae014812a89eb13d43ab477f85da2fda3b7c44b06d11db633780208bef06942fb41f1838207c20f9c213042a2c2a09dc13b03e5160627685808ed704b468647698442089c0e0852281ef134407b4767847222ea3b2c237046a1f8a12ac255046a08a43df4763845208d43dd41f3837e07cc129475f8196068210cc21912491d763ae826504be22223aec80304b21fea0f9c1cf03e609423adc543070d01c603881d281770e6c05d47598a3a1f022fdc5fb0389160627580d08a8f18e42a3858103891d5e12481f68eab06fc0b78171006618f23a8c14107bd1d3e129813b0836093a070c0bf01c116f62de87a508b50d861b080e88e0f0a040d0447988f21c1c46d88128a0b111c282474b820a0f023a4c0f5004202fc09341078a3a041a3a3c03b099903fe42f80ff128d0d3e1a783ef07d220a22d9c5c10b66152a3a2c5c503320e222a3c6390a8d1d0e38d89a88e7f28ac3f0453395c214cc571473d80320292295c5170a12111c295472d8a46))))) (q (q (q (ReplayFast.packedGroup 6 0x82610386fe8203101c2f0844b097a11dc2cc810104fa163c2b381f70b2e07840ea857310521ee4104427d880e11dc25e844b0bc2163c2b3810103ee165c0f081d50b3215cc00b822d0413082413e42af8aa20904096881a813f20ec42a8849013e1e12080c477055e0aac25e840718fa04042a04599855e04d407181bb068e145a2b5cba9022e2efa2a0ccab00b10d5606b805e8027004c1aa42ef80260bba05fc013017d038600980e08507004c141452f80261d0a295c0130d6d149e009882e80e3004c038404d80260132292c0130a55016e009805a85a3004c16844b9802612e228cc0130ffd145e009873c81cb004c07244ef80261d7a266c0130e9104860098120898f004c38d44ab8026149a24ac0130e410dfe009837e8013004c0044493802614ba244c0130911121600985c688eb004c2da4471802616b2237c0130a2d109e0098426883f004c20f444f80261a2220ec0130839032600980c88787004c1e141c5802607120d0c0130341110623d87df072e244a17ac441126a0bd4490443b8026296427743f983fe083c57d8af305b22bd21bac1ff041e2bea09ec01919c6142409e830e853b084419842098ad6126437d843b15b10676009875f00321f3a0ccc1ab0159064e009804d0e91062e00981b70e3105be07785dd07260dd209fc0130d15022600983790539017e6c28b0d00be2c5c18f831106362af458881171629017e3bf83f88077013c029813e8027179c18d803b08de179c01a84cd08e20c7c0098a1713fa045c4a840138bce11bc01a84cd08e20c7c107801308ea269201dc46f0bce353c01d401388de179c25080130077283c1088aa88027004c2f3846f094216dc2df87470b1e1d0401d818b0b8a017c21b812301121ec202fc5e708de12843a087331b322842009c2090316064c0b781d50bce11bc450844f089612843a0803b041206640ce85c501ea012c091805f0176013c1c38617002631d223ac4751295120e10280ae88eb266c08b898a88e30c442f3446f85da179a0d1c1a30ef6183222cc12308b111a60278053004111666b88d72888711c40178ab2887f189c33182908877085c1038abb0a1a2b121fccd8516190fde0d38d8a847f08fc22243ed88fa0b6c249401b847a1baa009c01b002503fe22a80fe879708242e9411788d6045a03ac20900e90aee10482ba870b17841c2434f85ce0d3a0b4c03502d10f2629286aa861706d442f428185021d3a009c01306150efe3a285bc81ff116407f43b9880e2a52165c2cb10210e162b2878c86f706fc0db863c86e700ec60c41a3834606940d3877286ab12f42e685fa859f0e1c1c28485059d0cc61988d8516490d3e19c89a286630c44596831b16620c74599831f158211bc08b432f87921af208bc06112ea045c24b881307da1bea177c4eb06f50b8e1a789aa85a70fbc3d24209863e179a0b3c2ef024603d66c38d14811b06dc0b38209024e06dc337826f13ca31ec04680f485831e7c65b879082cf036c09b8281036e059c141841d00ca09bc60542838cde0f0a0b3c209026e059c4748c5f04a2303c1834273981e1462104c137050219bc1398209036e04dc1378d0484e70ee41db834a843702841a5420981b603743aa41ad83d6322205bc027016d041e6ea81f2801717042dc85b10016003c083417381720b3a0b4c04905c6016206cc4751a8102be06c86270cc602bc6cd8b70815f02bc0b48b7f08d6036431185ef0c3e30bc188831b16ea2dec030859910260fb417f4169863a05a40f28ac882d32dc40ec8b4301b2189c0b481e316cd05a601785fd01e20c845bd40d996fa11946c889d116e202be18f8ac8811300cc0918a8e80eb0d5c022800b01b2057c197407392ea086c310843f1ae901c6039874280b707142448ce302e500060488273098601c402d8b9b15ae00a40008d950cc9000603884c304e6016c5cd87cd142e2efc000884504ea06fc09a82a705aa0b645d18d9f078a0d2c24182c105a5016e04884c304ea079c2618071108a000403a809105e209cc5658b9908be09d409a8573028a27443138623004e17f42f780850966016c0308495172210341a587a319ae303465c808880eb0244261827503ce01c426187cd0ae601d42598d950d9101d624b849502d21034000884500e2130c13a81bf026a335c6068171174e01d40448d71015e21ba0b4c07109861f34000884504e609d409a83e719ae30340b885d502d2022419541698ae605141e3886f07ee209c6a240899a7e12ac64783bf068a0e2c4e44001908a01c4261827304ea15cc0a281ad14162ed45038b9508d202240488ad1005205a42068ba5176205c466d886f175e0a44095865b0cca198432f8b470d0a17fc34f85ef0956021400083f707f212cc21d8339000e1b341e585d90886131c5cf86a706aa0dcc35c4089803a09d40df875901121d6400e8275081a335c6068541070d0226046808919c614240b984eb0eb506b60488071098609cc13a8135081a335c60687c10e1a0824535832b068a0e2417989bf0566176c0d686550c960cc42e5416980c2263c66a8cc480e3130c13a81690f72177c54b81690f72177c261827500e2158c42640718506160c2b3827509860244038428382d21ee413a84c30bbe21320b4c76504ea177c28f854902d2160c28f87d7181a09fa0b4c5df0986) (ReplayFast.packedGroup 6 0x28cc22f8027008501fe17280258602290c0bb815305720094519802708ca010a012c38d05aa0acc16f86730c0e0c340918983004a053c0bc8181062a113451b867f00c217fc056807e861b01241868a3b06f210b41de430d889a19ec2f8885d1106260a0a9c17702a61a6c3518c2f0c5211344ba8a4c82a70ae451f82db1466054c172c301148605dc00f8a4d05ca288c186834f068616142c38492861b05dc1868a4c8687007c357834e82a70c040bb8a43082a104c0f18a2302a60fca180c30102ee0c4c186c37f146d0ae61228345068605dc15c8299048a0c3420c841502f206042cf8413120e1e74201817104ae22b427086d686870d24122430d93060d2420c8413068a205c00f84f9029a16942cf814f0832104c5218a230b1a242c2bf86f70cae24fc456416b87fe04e40dc816a83bb0c34267845107920d0c0ee83c507ae12221acc861096a358215cc2b904890c061908a4c857305dc17382b885fb0b8425042b9803e0ae45188a3285cb105420981530af60fd215cc2e505720bf452642b985ca291c15c8301062a28da180c66b0cf2218217eca47057219c431482fc85cb28c400f4177803e05dc4a68d8512b60c74250896f06220b54170895f12ba25ac1808862817b139405e835882f70b7423182a682ef25ac0bb895d053208544ad417782ee0b9400f84170826357c4ad817b0cb61a1442e896106f236c41a3891282ef259414c895b12d60b740bb895d05ce091214ccd5f003d085616c8177884a124200fc01f042a0e7c14c896f02ee0c6c188896710b6257a14cc31f003f0a6410a839f02ee007c4ad8a4d1486216c18b8a36803f118414c839f003e2a94017845d062e29ca00fc177042e118400f839f02ee00bc1f889a71532119e6b9812300e9007e1cf817708ce00bc00f446782ee00bc1f84461853200bc23043f188da0fc2230c17708da08541cf896f12ce0fc640583f0887f01ac034843e88bb18244314299842a0e7c191831312de256c14c895e86030c0433b4215842a05dc23e802908ce360a122c419082623741a388d2842b05dc26582150622091406984f2848b05dc23e84cb042a0c6c1888a7307e21a8436e869f0d8e15d4122845d14ee29bc0e3c1c708c113ce10b898c848b0854265847d02ee0914534887d0d0e1a741f8831b14e509161888215899628dc23e8177042a28ec2e78313148508561898a4307e21a7c36382151afe081c51189c3048a276a265c37f08f912c61a388fa8903106420b848088bb11f40bb857507ce119c22e8079083212c427985590622132a2acc419062222842258d4b1846295a279c39f1466033419544b18aea119c2588a47004e119c021c043136112c618884b08997308c4c644b18832009c6118a77008626da23ec39f02ee084450c401f803e2aba066c37906720b3412680cd0866002222ec41908260d241a288fc889b0c544308a36887f270c0318a36803f105c209801e884b117415c401f85ba1c2400f439f83ca05dc0f18315063a0e7c4ab820b12a50e7e1cf821514450e7e265865b185e08544308a2885f30b6415c417785f22adc18e8a53062a29f4192897110c230bc32d8176873b196c6a442f985f225c41ce8a5306360c44555811714f90e7617c8971087e0be44ba897080e301bc038404388fa106420b80430386109415e437f88323674443867e85f30be418f8a5285f30a6418b8a7c8533106420a849705f2365433f426f8756317467d81bb0bc60dfc1da4269873a0e3c3ed42678362309a0b7cb1b05b62c82088c66f01ba04640c5410d8cde014c027818a81d70024166409f813e1edc0758235107503ae41d8785013e1edc0d58267050a195430280eb0dda0a62075c09f0f6e1e1442986d9108206ac13382850caa192c30986510c6a0e7c391819f022205bc137884f01d621642ef8275093a1b7c2ca40eb813e1edc3c286d9108209bc427819f0356099c14286550c961944305809112ee1e1404f87b703560f9c1f4885104d203ac36080d3021909be04f87b704ce0e4c538426990620e7c3c28723075a1a442e486ef108e0acc424832b05e618720b7c837013e1edc1cf87850e461fbc071816f01ae11342cc884f00be21441f3851d04ee15942ef868f038a13e43158559109220cc42a84d505661eea088c853013e1edc13381110fde038c06b805f04e20f3442c4111813e1edc3c288530db221040d58267050a195432586510c1609bc04886df013e1edc1cf878502e230340698111109e0eb42e486ef10aa0acc26a884884cf027c13282670fde000442c409f90aa027c429826900961fba134c39f03760edc41d82690c862162134c78504d21ba414cc3471091027e3c2883b09e620cc04f82290961027e02b884110760e7c391838d071e213c28a89950a3a08a404f82c9053217143f78cb10f8221622e2c0fb036e180c0c544f391d20e7e41d88550f0a17142e3810909e6214c1cf84b089e70d2427945c78f6e015c27945c5907608dc42b44f389e6215c420883b10921e1442a848d0dcd13ce42b884109e60e6c1a388528b7f08dc39a44f390aa20ec3c2884110ae08dc27945bd85e6328a2dbc7df01ae20721aec02106ba0f822dac23504521ef22d6c9bd1251166612f876a897b158c2c28cd2890707fc10880ae820304041a482b08413082413ec4830661)) (q (ReplayFast.packedGroup 6 0x28ec15c89da82c7106420a841708260f7c4818347125d02fe03f801f017e00f617e8005006e351401e8a3b13b60ae409940bf80fe001401b801f0832104c0ac8165001202fc1a0817311f9033617e801e81430f7c15f407f8052001403ac31f1465000e0148005003e000c2758075006e31c405080cd02e211c403f80fb0702289c0b18a8e82e3001401b866f018a0a34010407f800a007c2758c71006e00a420c806500d601a403f84710702277c4e386d514ad03360dd81b9151d028600280c5014203340af8c0482d70c8c00240a1800a19bc06280370142222a066c005019a063c1e540cd800a007c2758c710cde00dc0d0844f056e150a03ac9a105ba00140148987016204240a940038052001420a8417082601d44c88987016204244d082dd019a0e9400187390d2502c61738d5c80eb01d40148a61150a0b9c3378005006e0aec003c029000a106420a8417062e366c32d8c2f0d0a0d4c00380b105f600840248a5682a7105c20986951a91033620b8413074a105420b86930d2e1a143308351087a0a9a03ac02f00ea0b7423184170826042434a82a680eb001401b807505ba00a420b841300b20b9c6a486610d2e0e8c29b89f880872a640ef89ca805300a4002804303ca0a640a9404382d60a64066802902d60b6453b8863008619da0a9c153149905ae18b8004826700141928317149a218c51b402980520a640028325062e2934066ca3710c6033433b412b80ca019c29740298052199c1ce4115841e27d2066c669090226c2021c66900530be424089ba804b083c509400582660c4c0218029134200940218029000a265c06682dd048900a60668115000a010c01281770b5610641a3802902d6091440a88a702e223fa014c115068e03340148005026600940bb85ab0832105442188d7115624240958171829a053c54382dd151904ae01281770522198434f841508260fcc09589cc819b0d2408a402980520c540994029800a05dc0128029082a104c5528a99155e05c445f817a800b04cc0bb8025005210542098181000a05e40a783f30d361a7c342866110ba0a4415282d5062a04cc53280cd151105e6021817d130d00160218179134205dc0128419082a105c209814f07e61a6c351869f0cce17fc330899308720af40028cc48303010c012899d02fa297410a8aa082fb0bc408a84310266007c19c8049067e2c0c40684ab08de22442b2850282f30094231817700520b6421282a6826705dc0998861185e196c6cd8024826704cc021802502ee10542098a73131a053c1f9869f0cc2366a044c3791b620d040444133822a0fec08a8419082a12c208ac4150826246c0bb801f09f216942cf841302660f9c1898321080204544938179029a15fc37b8657127e22da08ac115082620720bcc04302ee0094014898d08ba269a0b8c04302e205da099c1330606222a0b8c9a7029e2a92099c115004a0a8400f84f90b4a167c209832b194612b426187fd026605c44a188c7091615f20b8c5ab0486007c27c85ab0b4a167c20988cb0d9e15f2099c5ab08261e044158287100504560218115064205c208ac41508260454201891a822b222c1a28043004a0a8420a859f08261b04195833d06720c0c0c088ed12761e9c08a85c9102224f443f848d046604343f44115882a222c209830312760d14476818106720cf419d80430d82007c27c85ab0b52167c1c68115026605e429c893c82f314742a28485071504561c6841508261e9c2cf84950fd2230c08a832d10fd05c60f1817082a70b64557404385ca054c12680d3004a0a8400f84f90b4a05f40bc859f08260c042758c7106860d3c1a2866f0086077419583e7058e095c17b857f0dea1bdc309865702aa0a2c40142f782fa167c209882d0f5a17dc46542c785ca0c0412680250542007c0a984eb18e20d3c1a2866f00860b1c05988b0858f0b94180824d004a0a840ee832b069e007c2758c7102a60d1433780430686104c17b87fd02ee009401483591451077600f83010686243a021c0c509d6100c09c830d065611cc02184a3181a302c16381dc869f054c445434385ca093401282a10802130c195430d892a03740504301849a0b9401282a1003e0c046d183dd065613a46c6430185ca093445281530826100c40e82f785ca10041f3815301a6007c27c85a502fa05e42cf841305ee055430786130c9e1bd42bf8943193e232a17bc2e5080610040a984130ff90b960a9856c857330ac05e4153803e106420a8417057206ec1a381531a7e240c4ca83ab0c86141a0a9c349003e0ae40dd815309d631c41d5826f07a6141a16fc04d03cd054e00f824d05720d1c17283fd05be054a172c3dd02a616e41d58c5c85bf141c137c51d04dd0ae620c8415068e0ae41fd88fa85730d1c12680250542007c20c8415082e0cac15c858b00861e640718507101234941d4890285730d1c20c841511f6247c071424d849a0d1c1268313003e106420b828d02e60ae4071896d11f10ae600f8313049a0a343cc81351a4a012c28383b31a110a36372804b1ae105ce3cc81730a0e0ed44068d2501c505ce09a80e3076a31dc0b9424d8832104c47e83030ad9060620a841708260934181892e82a7106420b88f880ff0a3460e404389d60bda012c299148e00945268177008618944ba40438d3e0094526817700fe) (q (ReplayFast.packedGroup 6 0xc32240df834e0fac6cb40af88e604fa02acc1d01b63712017cd871a12149c06f4015805e005402a8883015d005600a80af806e2f0200ac01517d601245f78411180100560178123002a0ca4017812306ae060c573811b06222fca017c02f06362f0401b802f18022ff40c682db17de020c0b483070cde015406d818b083a02bc01d8bdf0b2e098a0c5c34116062282057c055005e30045fe818d05b62fbc01089d902d2047c59f847f17820c445f982950cde01240c58ae7030600d420e8193169e027424f861f0d6a13740ff8247015d06360c58ae71802020c05b8b3e83170c7c017cbeb005e2ff416e8c00805f2fac017857117fa0a9c32e85eb178230044b18b3e80ab015c5e0820f0662120c02a8dc4830711ac59740ff855a03fc423413384a6121c1f240cd819a0d5a088c209042209f2064c0c90265037604c809e8033006438840db81b60374025866f00ae013c10d8110830308b401e417d91d20a6a041c8e7010600f20bdc48316b103d612f80f480d70e5c03541798a36153a07fc52101fd004e25b80128287050c10c417788460baa0b9c4830ee105c647b839482d706fc0e64165897e12e20b1c19705dd05860f181f282bf120c380415d90e208a4451415b846a1f820acc8cd046a08dc3f6415388de363209ec5df0e060712010c119004104de22384530a36142a004c483001103de28f80f6826710ec1b440c9945e0322090c55703da098412040f5825a3402039c46b00e5024617680911a9e07ca048c0351a9e024407380c316c10246048803501ea013c18d837a82370514409411580be083c54f410d837e102401886c4821706fc69c818a81df038c3c1807481d3038c2c4807481c30c2c1bb8802807b00f43bf8804807b201418d8311063e00f2066c15b02c2068205fc25714e102f6667809e800b0d0400240b1838a092423a40a3813202b46048cce80ff0bb46a7807f0143085c03a408988d6204a03fc31b177a0c7c56c8311175a0c7408b8bc080eb01d403f831b15fd01d603a808915762c1418e8b09022e0c445804089863e01d203fc2a100eb361457f402d805a1412036c39b1a3d01ae07781ab066d01a60c283a680cf0d9c082854c80cb048407040638bc232d202dc19f03cd010e1c184eb143900e60c682d30f520fac3d64037841e0a7200ec6751309003e06b826500bd000600081e109da09c40fb858d001e162c19583450071003e276858d0b0e162c2c281c1003a14040218421099e09c40fd8039001e30a45a6401d808613b44dc858d00b634441b380e908ee018c016821f006e161c2c2827504e21f940fd801505a2361c09381bb01760074032872515bd01961078a1a80c7162c00081e100b613b44dc858d06ce03a413881fb00321294195405b806e17e413886ea806f162c01b804384e2355a01bc0370a0200040f0858d065613b44dc804311e60d141a383390f2a09ea021c00103c216341958271007316342c384ed03f6282401c4037800207842c6832b0b0e161427681c10086016c01b834b086609c40ce405b800207842c6832b09da161c2c281c100b5010e2c681e100020cac27685870b0a0704021805b83f214c400c84a500b5010e00081e10b1a0d1419584ed0a1213b44dc858d0b0e0eb41b380e9007209c46ea40018b0e13b413881f70b0a11dc00084210a110006276827103f6003c0fb84770b0e00040e084cf033a30a4284866d020206f201ecbb1176a2b4408b8ba4807300641878457089204f201bc4cf060a16ea000c27500021f942068704800304dc634800109da07040db80370186170c03683c2806f075c3944029898609d42ef8029081a102a014c091006e00a400080a3021900de04881bf0a0200040f381b701b600dc31c8cd703a205741414037800206dc04881e70bbe13fc280850b0236013425384bd0389000e0018182805b161c2c281c480531d5c2c686c0804b177c4144021808e342200fc56519e900265de820716b5001e1a08428800b0b3c16640038012000c0148005003e10540038a0b13f2012418b80b11ae627fc092897b064a009450c8a0303b62172003c0090042118c003802f1886000c002831714de018c4318042800f00240148005000e083c2338986800f0014178812b003e01240588d73024a009410780050cde00c40038990804b0bc40444021800600a45498a61009235cc01289a0801300a400f80091a8628cc0248d73022a260a004c003003e28fc23b80030052001452d8021147d000e0028317000a00dc0018009005a02c4084815305ba29dc22e81e5155d00de014803700120b7453040378052000c0048153021627e2004c029000a01d40048115000500260028037003d000e0148005003e000c0048983130e00de23b802185c200e2004c003000a007c03f8009004201ac03480cd087e27d451b89c30cfe18c462b823d03fe1f944ed4021800a057c03f801f007a00140af818500fe00dc00f81bb0cde05ac0328021018a019c25083190141019603f801f05fa01fc00f806709d631c416282c906950026001807f000a02fc3378065017a05640048616817b000c05f866f000a00dc032807f003e033403384eb18e203140b880210592222a033c005006e28ec099867b0be202f460e89da80cb001400f806500d6019c341844f181e336c0b18327087e) (ReplayFast.packedGroup 6 0x11cc06884ed02fe03ac0b7800681d706440758a2f026607f2068c0d1015d076e261850703a7048c0b041d184621b320e6c7370fee14ca0e0c83909fa2ffc29a8bf482f316dc2c48a71041a1cd2021c51d0f5e05e41d6818f0d1e0f8c02141bf837e084c1078b88837f361458f41bd83621e020dcc5890312017a03dc66f00f506ce3378468827b19bc09e41af8cde208201dc66f0075034633780d0835719bc39841658cde05920d4c66f0a31067633787e6802319bc008419b8cde13320c9c66f0a4505fe337863e828319bc0a041798cde12720bbc66f0c7105c6337861a82df19bc26741398cde116a073c0e7027105b6250807e82b7286c0b782d705ba2ca2090c4eb150504665e0820716bd0456671850718de074a083c73b078903fe688827f151503ce2da87c90456219a030cb8b00c20206107805e80c30204030831d1b0a2f22040cd85063e2f22030cadb01a62f74030844306222f22030c9750c4617bc31385fd0c3e30bc235802717a6045c0308497010235846ce8c4b09660bfc0d2812f099205543088c1e81e3041c05340ed8002141a073c44104d211ea051c2f30145037e33787d31352150c1df40dd8fa2168c59c889c815b078c5b040a7822a082c1098074813b163c27a8596813709dc3df805e812709c42c8407787aa01da043c399007901ee2b483e080331dbc614400983ca2b2c0ec8b4503c62e04004809d1731002631385fd004e03c41908b96800b048c1838119023e00cc06d866f0c8600241f38c1d01ce107c1108093000a006405d803d13ba1e2435d87128013048c08f864300f6078413882570986013c0198c7d0a8233fc019804f0a82048c183811901b60d2c04d832b010e020c004815f0906045c3b04087810e002204dc11f0066048c337852b067a1332043c66f03360c443a88387010e05c40bb87ab11921c4c2bc86f0810f00f43898a710e3901ee2618597064600cc02784c30232047c0f3804d0e2e2d82036cd5b0a06139c1c3406380da0634031406d916e021c49388970f3e037426286550c0a06c40564063810e225c45b8013103a096c326864100da249c13b80a700c61f7a036c013116e021c44b881d04b6194431d864d0c8201b443a807b03d632243ef80e3046a026a03dc81d0f3e004c04388970eba037c26185df0cde22dc12d86510c76195432686410ca61b4c036887500f6192c0968753048215442a985a30ab6157448d84210dfa18ac47e884b0486067422f833480db04b4076822902421f7c49b806d124d037e45b80df0f3d01b6036891281bf096c32a86050151029e096894f024207ac64488748137035c03a4087802622dc3cf809f0132176c04387df046a1b42043c08d103a09943168c9e80c7038c0c940139172004c0d5822902b621da009c013122a021c49480a70caa17a40318923072205fa031c0871252004c0798063176605b2031c0871252029c32886e30bae03cc00989150136207c69185ad04ca101c031408781e6015c04d881f04ca004c48a88df01be248c1c7808681bf037c00b80f281bf03cc00980df12460ed41db85e302f2015c46f8d6506361cb2009c01301e7026c0d040138136207c00989950a3a0d34036892b01be1ac4491891d051e09ba06fc92b01360f3440f406d87621d62009c7a10136207c0d289290bae029c32a85e90c96004c0c281bb124601b448e83cd035210ac495839b07ce159446f80ff07c501b606f8922802724a405386550136207c036892300260f3449540139252175c2f489230136207c0d4839b0026237a06fc5e90136037c40f406d80da03cc0b6c05711bd03ce04d866f05aa0eac07d8053027e001400c406d9252029c32a85e90bae01b430c892280db1e8402b806d11bd029e04d83f7103d026e3d088b90362029c49585d101e61f84025892301360f9c21586ad182a03740564139877a00f2079c8b90f42029c079892a814f029c46f8135031a248c494839b117216fc49440a7814e015c3f040a7814e0d2449140a78f420d1447f88b90bba08d4287409b9172012c49185dd01b606dc3d080a7036606bc48e88ff027227ac04d816d00f2144a0d7c0a71256012c49185dd01b606dc3d081b3123a32944f5889900f209740d741b392561e840d98d2707d21a9c35486b30c821b6c32b8d070dc2226469e820116e5004e45c80a7103e24a42eb87a1013e026426181b1035609e439a82670aee0f9c1f5838d072201e432a891d122a1814325801301fe0caa053c40d014d03fe1a288ff05e602f2009c7a1068a23fc04d83af01f619bc15682ab0fd615a440f8cf506ba0fbc07f82c512560c24009417f8a76248a031c17f0f4206c463b83b500c6237c1d58915037201e42618101068e06ac19588ff05120bcc04d82b50caa192c19941b98f4205fc0d7c999013d06ae11b892882ff17742eb8923076a24a2053c0db0809004e2008da306b60ebc26c818f0aca0e242d885c10026163c66c832b00f2029a087c1b3035e05fc08741a181c61cfc03a40ed825a08d40d3826501da07b410e82890b36167416180f482b723a40ad419d8b36168c26d419b8d1a036c1b9419384d60d520c6c029081a16bc13a85928317177c54b418381c61c5403a40f3846a037407940058dca107c07380c50009043606d81b718f6043209fc0db05d1046e06d819a8007)))) (q (q (ReplayFast.packedGroup 6 0x14b4071808718e21b94084831b16a22e14025837117060b9c3e340538636014a025c2d50095014e0798057009e0574025c2d10e4d01260298501001e177c02181c50912012c28e851b084213fc014859504ae000402480f300da015c027815d05a20ac41fc406d81a631c4372807900da305c114815080db01b4114887510e618543f9406d8f2222dc056860f0d52321c0094049801e010c244804b0bbe165412b80290a02071428e851b084213fc27c804901a631c4372807900da22d443385f504e22212036c501001e010c24485df038a146c014851d00a6012c2ca804909fe31c4372807904ae01b441f806280f300cc03d406d8052003c2ef8043038a147402984890096165401e807900c609c405940498052003c2ef8043038a1474029848900961654000803d0a3601d40368363040a2d6c5ab807906de2d54024865880f3244c48883eb103101b600785df0086071427f85010175014e00780430912177c0e2851d084200a40298407076a038c2da8075069204041a38783084e1cb2035c0bd015d014e00785df00861084014801701e603a2021c4ff0a02177c0b7809f00f20f9c02183b500a61e4445387c90132028c300868100da0acc05588a300d622cc1d4882281570d2402140a383321e42029c02900f20f9c02183b500a61dd411a818280a700a403c83e700860ed40d1850109fe05bc029800f0bbe165412b809f0df2004a021c50109fe05bc029800f0bbe01e41f385950b82018c021825714e20e34285404389fe140400980630bb201e41f3809f02de014c0148791182e229c35f8c9309aa0bcc15983d90a2a010c2c487c9021e228a03cc013013e031c03c80630d860b0203cc0d7018e13fc2808013013e05bc06c8791114e069404c80790156055c300812d025e1a0444288b519260ff42de407989fe140406c879102de229c06b81a5013e014c03c84070202028c19540d981ae031c27f85010026027c0b78029034e327c32a864d0c2618cc06c879b03d2072400b80e30e2a017c0aa8c85000204a43cb878e81b3035c06384ff0a02004c64f86550c2605bc06c8949002e224c2cc87d881b3327c0d3851081af031c27f8501002605bc014877d10021ba440a40c78026027c01480c70efa20040d880af0bb6035c4a4881c81af314421540c78026027c014826503121e444a4855500c502f621081c50502073c0bb40bb8a3a23640bb400f8ace00a400780af031102b645b88b509362002007c029015a018400786410c9a19142f485650026018c64e8791182e321a056c00f0c8219342b385850b0600a41da81a3017a004c0578c9c801f15942b385850b06154c01480ad001e0ed407180bd015e017c06382af03d60ed407180a6815b159c2c28029015a02ec05ec0e3037102ee01480ad0aca159c2c285530b7202bc071805f018e0abc05d80bd0e5e1ef2063c7c501ae1fe205ec1eb044502b62b285670aa600a40568189110a22d405d8551035a219a007c8b71236225c3ae881d1a06154443a81eb1912038c00787de817703d4681881a815b16e42ef854f071a00a453880ad0e6902ce1c9838f06da06d42ee80b30516194431d8cb707ce001c2ef8595000202f464480bb10e2057449b888e817b32dc1f381b50bba0a2c32a864b09fe00a43d983eb0fba28041798303017a1f6205dc007016632dc1f385df0b2a00041b681b50bba0a2c328863b0052322406c83eb017622540638872817713fc05d8a0081b31fe43f980c7845224da05dc5df0a020c240bb8a4f038902ce01480af84b209943fc40ad845223a43f8409b830e058a043c0c304e501de0c984d080db027c4e788a680c30ddc18581bd01c1001e0cf8007068e014e0f181e500a6018426084c31b7a07ca030c32100a600e4061819f069610cc21884c109760184071819d08362964286406198ce13ba029c0ad0072014c21884c3015d014e0cf834a8073012c01c80ac8097130c283806110da178c0a9403980da012c02981f909e2112c2298a8b03ea15340cf81d903c60f940c78387007101b6025805303f2112c22a845303ea15340d4819f1aca00ec22581d903c604ca030c19f000d00e6183803880a7030c063819f000e191c6c3404b833e001c0298793086a0d1c1658039009603e4059812680a71e4c1908347196a0b2c01cc765010d001e06c800700a6130425d806d02ee026c0f281d9062a05c401c806900ee06cc2c0850a8073036400381e300a60764027809b0176303c0b5806d18be0c8418a81ab0efe043427c84c3095a1efc030871f05c6305c23c8039036203742d0872b045220d205dc06d11d20362036c0d9098212ec0ce8007030202ec00380d90986026c26080fb00d903666c38ced0136361c0ec81e30986141c0038c5f01b2375405340d9898212ec0bb8c59049e094c0fc818f044d026e26184c10976001c04d83070bca058401080331a121da402487b901be00f204dc0070642079408d81e3098212ec0ce85470986078c0ec836105e9001e19081e3000e026c06c8882813707cc003c00709860e340f180eb1a121c146c681d918b205e404d40eb8986001c02380490242363206cc0d90d320114024829e81b30f14003c4c303a6243c027812300a6130c0e989e903b604740f1810b11d20ec40ec812501b2001c2638141081e034617a81be800f) (ReplayFast.packedGroup 6 0x1c4eb81c30c4217ac296820b03fe083c02f800b00462bcc6a68af48017003c40386af076e049454580cf0e0e13d46ab8489011a007c26940099b0e00240b4801513a607fc1078047008a024406680371a8611dc07f822100462be457a82db0ec50026004800b0072082c107805f005e08ec3dc803702b604146b2852906ca00b2017c00b0072082c107805f03c207fc0178a7500462bcc57c82dd0ec500be6c3800b060e375411e8a8b020a001c105820f00be075400e870f02b604dc6b2401d957e2c8c3bb8aec802700ac00380168017001c4eb8d87001606140c3801d0026075c0f080f103e6029c1298a8b0b72089a009c0070056070c31386630025007600581871b0e09fc00e81e103e62a2c053400b9b0e002c01781e103e6029c545827f0e9500f61058080805f002c00389d70056070c31386630026007600389d70056070c3138663071a027c6c3827f002e003c54586af007200bc00e83a91ac900e66c28002803b0d7c117801d04a9008e1ba878a8017361c003818f032e011c4c2800b01e207cc05381e70ade1c1c1258105078207cc01484890d5e0ef41a384d28017001c4eb804700b2008c0e186270cc6002c009c3c50026005a005c00713ae011c02c8023038618842f586270cc6065c6c3852d0016005c2a2800f01361abc403837d007229d40be807701620d1c51240398e0e00bc00180750f1608146a68b54805f0fe43b14017806e005c1548002804f0aec16f401f800e050c19e8a54803b02640e840198906046200bc03701422f02000c001076e141a008c02903e636a4661801101a1004e0008506801b03ec00c40099ae23422000c4070026040426180010b4e00340f3808f011600242198347026a145c027876d014a039405340138002002421984c319ae17842d38347069200a41e0801301920072009c101098600042d381e7001b210c0eb832a8013178421b8187196a000426185950ac2158c66b85a7068e0d2401480090272040c1cc82271501002600083b9005202e2000c1e30bc200241da8039068e003455680010a4900360048001068e04042f08cb5037604d42c78385013a078419584a907b6003403780650221000663f8cab000231f2004c0170eca04d412b8349068e068c0718183034203a40778075050a004c28887d500121f6200dc865000500660db80db024d002624683a10a7d000e00a803d00ea000c1028b528007005427d80091736007c0178acb00062e4c01e8075029a2e040ea8b450932053c00c801b039500665c98b970c5e19f41028b530f2a0f441e380188007005427d80091736007c0178acb007a01d40a6814702922e6405a8297170207545a28499004e27cc4e88b370eee187c23f86b50526138c01f8041000500f600a801f028a13ec0048b9b005e2b2c01e81d5168a01245c980c5027e22a2024c009173612645cc8033009213ec14b89d10c3e1ad42728c1d16a5012623f8b36807b2e04019805504062d4a017c1d703c22d145c0831706462e445cb82130af601d4197823f088a1af45c98b53047a0f1c0628d5909ee04141b5401f802a007c565832303c22e040eb8b45001213ec5cc820316a62cdc23f831717022e6c5cb857b17220a54109844518da01d411e84dd0fca1d3200fc015003e2e5c01781d5170200540048b9b0af6009c27d8b9913a205d431386250c4617f432485ef010a137c02e84d70da209b410987cb040608f403a87e516a500be0138009173614f45a2401f80122e6c1898089172100662f98b90802b01fc0b3831105da01fc18d8015063e05b41838035007a073456a8ac315b22b34569847f0aea06545678091018a00bc4968019003e06ca01ec77f05da0c6c00a803d02da11ac4ba861f0c4230bc2f58049177207045d3807307da0224385804b1b3901264ba86230bde189436581170ad62eb42ba81c6802b1dfc00a83111755005603f84590efe01fc18f8ad705da0c6c5dd84a1002a00845df8465006a00f40418b3b08fe014c08f804f00920b6c10389d110261c2c5af861f0c42052c38b8c2f0bd601342478b4b11c62a42029c77f177e2cec23f807f05da1284041803d063e2b5c013816917460b6c3c3404b834a238a024c0270f0d010e007830680730eac65a4025844a0942009c2d5002600941db8043071a00a412b8a7100c500960098025085e177c00785490a361a640b28c7c804b004c16a800f020d005e00780248027003c01c85df153a163c02483e70a96147c00b86fd031a018401482570026018c62389770d4e22d4433864104e2340c4424049801e177c2a5851f153a16cc37982d5009203cc0734049801e177c203813d0b1d010e45b8043031a01841c680070052095c0258013025a1b342ec81d10d4e1aa435684af012e0254320860f182a012405488b500fa0fac2af83cf0262035414a85ed1521012e003800f01262212024c00f0bbe1bf2021c18d1002010c1c680bf0051010e0c680610052095c4018043031a00a412b80490c6e193464e882a8093063402582290091012e0c683b1104a00a413887fb126e01261dd87f480870e343da8235050a194430585b7022500a600780070315003e28080290bbe003c02180490b1a012c03580bd0311012e024858d0a02003c2ef8043038a122428d842109fe00a4025813b014d012e28e8053007a)) (q (ReplayFast.packedGroup 4 0x2dc59a40099b4a07ba002c1e100560004178819f0036275c0e186270cc6083c16a8005054e2c8429b8b1c800b1c3c55f8b21016e2ba2000c001006a00142508015000f01542414005800200546a78036800300240008033000a078415d804f0e2e3614001c003041607fc5b140058012000408f8021000e002c00281e7004e00cc02781b30e2e030408a8b60800b075400480010016001401980070a0e01542b98d85000607fc5638b6f05462d02002c00903aa00040038005001a1c3c019805502e5003606d8277047a116401980550906057c00c817302f61ddc16e8b488017047c0108459000e010c62f88e9060e303c00581e7004e047c06d84590066013c0d9819b100e030401287c28017036c112803b04ed00060058001001200e40068c7f0459003601c803d01da00da000c009000200e401e81d511d2083c0ff8c5f060e010c0348007001e1c3c0ad89b5026e35940068c5d00ce0892007c01d15e608f46ab40018002002e0f0803d0071000601c8009000e002c4eb802b0386189c331801300020494105820f00be3154195807106960cf40d980e501fa08b2005c009076e002c01881d703c204ac07b81f3014e00a43578a8b1aae032c0468010801700ac00389d70386189c3318009076e0eec00b80390762003c3578d650056) (q (ReplayFast.packedGroup 2 0x6ba003c01b0416024410882d5101e006c01e803301220b5402d800700071c3c00140078fca07c4607400580020bb4000805700160014000801b04160bc404f81590f721de404c800718aa002441e82390bb207443528a6a800f00cc003400b800a000417883070a5a078400d81ff05aa00243878b6d158e) (ReplayFast.packedGroup 0 0x400d8005007a024416a8051000e000c02881ef0186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18907 : (runProg 6 (evenMask 217) (s18907,get4 s18907 0) p18907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u104 (R u88 (R u68 Z398 68) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s18907 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z1292 26),(R Z6464 u92 92),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u102 Z2382 102),(R Z7852 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3392⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5648,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6656,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2610 49),Z3680⟩,⟨⟨(R u79 Z555 79),(R (R Z5821 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1897,(R Z7110 u92 92),Z1897,Z1897⟩,Z3002,Z3886⟩,⟨⟨(R u15 Z739 15),Z6130,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2230,(R Z7633 u92 92),Z2230,Z2230⟩,Z3208,(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5176 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1388 u83 83) u92 92),Z6494,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,(R u127 (R u79 Z2447 79) 127),Z3489⟩,⟨⟨(R u79 Z341 79),Z5707,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1712,(R Z6691 u116 116),Z1712,Z1712⟩,(R u113 Z2731 113),Z3747⟩,⟨⟨Z604,(R (R Z5846 u42 42) u106 106),Z604,Z604⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z7134 u116 116),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u127 Z3056 127),Z4184⟩,⟨⟨(R u79 Z757 79),(R Z6159 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2262,(R (R Z7657 u92 92) u116 116),Z2262,Z2262⟩,(R u63 Z3237 63),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1470,Z6552,Z1470,Z1470⟩,(R u49 Z2515 49),Z3589⟩,⟨⟨(R u65 Z437 65),(R Z5742 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1797,Z6900,Z1797,Z1797⟩,(R u102 (R u86 Z2798 86) 102),Z3800⟩,⟨⟨(R u79 Z659 79),(R Z5869 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2010 104),Z7413,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3097,(R Z4548 u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6310,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2292 u106 106),(R Z7687 u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u127 Z3257 127),(R Z4988 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5507 u87 87) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1507 26),(R Z6591 u116 116),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u49 Z2543 49),Z3637⟩,⟨⟨(R Z507 u106 106),(R (R Z5772 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u104 Z1845 104),(R Z7028 u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u49 Z2921 49),Z3858⟩,⟨⟨Z709,Z6079,Z709,Z709⟩,⟨Z2128,(R Z7577 u92 92),Z2128,Z2128⟩,(R u127 Z3151 127),Z4695⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z6420,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2344,Z7743,Z2344,Z2344⟩,(R u127 Z3293 127),(R (R (R Z5039 u42 42) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z5150 u42 42) u106 106),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u26 Z1298 26),(R Z6474 u92 92),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u102 Z2389 102),Z3420⟩,⟨⟨(R u86 Z281 86),(R Z5659 u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1629,Z6667,Z1629,Z1629⟩,Z2652,Z3703⟩,⟨⟨Z565,(R Z5829 u120 120),Z565,Z565⟩,⟨(R u102 Z1905 102),(R Z7116 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z3015 u90 90) u106 106),(R Z4032 u72 72)⟩,⟨⟨(R u79 Z744 79),Z6136,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2240,(R Z7639 u92 92),Z2240,Z2240⟩,Z3220,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5184 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1395 26),Z6503,(R u26 Z1395 26),(R u26 Z1395 26)⟩,Z2477,Z3496⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z5726 u96 96),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6698,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2743 113),Z3759⟩,⟨⟨Z618,(R (R (R Z5850 u42 42) u106 106) u120 120),Z618,Z618⟩,⟨(R u102 Z1969 102),(R Z7142 u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z3063 127),(R Z4356 u87 87)⟩,⟨⟨(R u15 Z762 15),Z6164,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2274,(R (R Z7664 u92 92) u116 116),Z2274,Z2274⟩,(R u63 Z3242 63),(R Z4897 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1480,(R Z6560 u116 116),Z1480,Z1480⟩,(R u113 Z2526 113),Z3602⟩,⟨⟨(R u65 Z447 65),(R Z5748 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1809,Z6970,Z1809,Z1809⟩,(R u63 Z2814 63),Z3817⟩,⟨⟨Z682,Z5902,Z682,Z682⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z7431 u92 92) u116 116),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,(R (R Z3119 u92 92) u116 116),Z4636⟩,⟨⟨Z1023,Z6330,Z1023,Z1023⟩,⟨Z2300,(R Z7694 u116 116),Z2300,Z2300⟩,Z3264,(R (R (R Z5005 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5602 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1516,Z6607,Z1516,Z1516⟩,(R u49 Z2547 49),Z3644⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5776 u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u68 Z1853 68),(R Z7058 u83 83),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u113 Z2943 113),Z3864⟩,⟨⟨Z718,Z6088,Z718,Z718⟩,⟨(R Z2134 u106 106),Z7588,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3162 127),Z4716⟩,⟨⟨(R Z1153 u24 24),Z6436,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2351,(R Z7766 u116 116),Z2351,Z2351⟩,Z3318,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5155,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z6482 u92 92) u116 116),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,Z2401,Z3455⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z5666,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6678 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2670 u20 20),Z3724⟩,⟨⟨Z588,(R (R Z5838 u42 42) u106 106),Z588,Z588⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7120,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u63 Z3019 63),Z4092⟩,⟨⟨(R u79 Z748 79),Z6147,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2248,(R Z7644 u92 92),Z2248,Z2248⟩,Z3225,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5192,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1401,(R Z6524 u116 116),Z1401,Z1401⟩,(R u104 Z2497 104),Z3525⟩,⟨⟨Z406,(R Z5731 u96 96),Z406,Z406⟩,⟨(R Z1762 u106 106),(R Z6704 u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2777 u22 22) u38 38),Z3763⟩,⟨⟨(R u15 Z634 15),Z5855,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1998 u40 40),Z7169,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3085,(R (R Z4444 u42 42) u106 106)⟩,⟨⟨(R u15 Z766 15),(R Z6255 u83 83),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2278,(R Z7678 u92 92),Z2278,Z2278⟩,(R u127 Z3249 127),(R Z4910 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R (R Z5489 u42 42) u87 87) u106 106),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1496,Z6566,Z1496,Z1496⟩,(R u113 Z2530 113),Z3616⟩,⟨⟨Z455,(R Z5752 u96 96),Z455,Z455⟩,⟨Z1815,(R Z6977 u92 92),Z1815,Z1815⟩,(R u127 Z2849 127),Z3828⟩,⟨⟨Z690,(R Z6054 u92 92),Z690,Z690⟩,⟨(R Z2104 u42 42),(R Z7567 u92 92),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R (R Z3123 u92 92) u116 116),(R (R Z4656 u42 42) u106 106)⟩,⟨⟨(R u86 Z1059 86),(R Z6340 u116 116),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2326,Z7707,Z2326,Z2326⟩,(R u63 Z3268 63),(R (R Z5014 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5610 u42 42) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1535 86),Z6612,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u49 (R u18 Z2551 18) 49),Z3651⟩,⟨⟨(R u15 Z525 15),(R Z5783 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z7095 u92 92),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u113 Z2953 113),Z3875⟩,⟨⟨Z722,Z6099,Z722,Z722⟩,⟨Z2192,Z7596,Z2192,Z2192⟩,(R u127 Z3166 127),(R Z4733 u72 72)⟩,⟨⟨Z1273,(R Z6452 u92 92),Z1273,Z1273⟩,⟨(R (R Z2369 u38 38) u42 42),Z7811,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3324,Z5115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5172 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1311 26),(R Z6487 u92 92),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u63 (R u15 Z2421 15) 63),Z3463⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6683,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2707 49),Z3735⟩,⟨⟨(R u68 Z593 68),(R (R Z5842 u42 42) u106 106),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u102 Z1957 102),Z7127,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3045 127),(R Z4112 u120 120)⟩,⟨⟨(R u79 Z752 79),Z6152,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2252,(R (R Z7649 u92 92) u116 116),Z2252,Z2252⟩,Z3229,(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5456 u87 87) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1410 26),Z6540,(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u49 Z2509 49),Z3574⟩,⟨⟨(R u1 Z423 1),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1786,Z6712,Z1786,Z1786⟩,(R u86 Z2788 86),Z3771⟩,⟨⟨(R u79 Z648 79),(R Z5861 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z2004 104),(R (R Z7338 u83 83) u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3092,(R Z4502 u120 120)⟩,⟨⟨(R u79 Z788 79),(R Z6280 u83 83),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2288,(R (R Z7682 u92 92) u116 116),Z2288,Z2288⟩,(R u127 Z3253 127),(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R (R (R Z5493 u42 42) u87 87) u106 106),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u26 Z1501 26),Z6572,(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u113 Z2538 113),Z3620⟩,⟨⟨(R Z481 u42 42),(R (R Z5768 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1821,(R Z6981 u92 92),Z1821,Z1821⟩,(R (R Z2883 u24 24) u40 40),Z3832⟩,⟨⟨Z702,Z6062,Z702,Z702⟩,⟨Z2109,(R Z7573 u92 92),Z2109,Z2109⟩,(R u63 Z3136 63),(R (R (R Z4664 u42 42) u106 106) u120 120)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6410,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2339,Z7726,Z2339,Z2339⟩,(R u63 Z3272 63),(R (R Z5029 u42 42) u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5636 u42 42) u106 106),Z247,Z247⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6620 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z2593 u82 82) u116 116),Z3665⟩,⟨⟨(R u79 Z544 79),(R (R Z5817 u42 42) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1892 u38 38),Z7102,(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2965,Z3880⟩,⟨⟨(R u15 Z730 15),Z6120,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2217,Z7626,Z2217,Z2217⟩,Z3196,(R Z4749 u72 72)⟩,⟨⟨(R Z1285 u90 90),(R Z6459 u92 92),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7846 u116 116),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3372,(R (R Z5131 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5144 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z6471 u92 92),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,(R u102 Z2383 102),Z3395⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5655 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6660,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2632 113),Z3686⟩,⟨⟨(R u79 Z556 79),Z5823,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1899 102),(R Z7113 u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z3012 u106 106),(R Z4002 u72 72)⟩,⟨⟨(R u15 Z741 15),Z6131,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2236,(R Z7634 u92 92),Z2236,Z2236⟩,Z3209,(R Z4767 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z5177 u42 42) u106 106),Z35,Z35⟩,⟨(R (R Z1389 u83 83) u92 92),Z6495,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,Z2454,Z3491⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6692 u116 116),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u113 Z2732 113),Z3749⟩,⟨⟨(R u68 Z606 68),(R (R (R Z5847 u42 42) u106 106) u120 120),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z7135,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u127 Z3057 127),(R (R (R Z4342 u42 42) u87 87) u106 106)⟩,⟨⟨(R u15 Z759 15),(R Z6160 u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2263 u42 42),(R Z7658 u92 92),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u63 Z3238 63),(R (R (R Z4887 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5467 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1471,Z6555,Z1471,Z1471⟩,(R u49 Z2518 49),Z3593⟩,⟨⟨(R u65 Z440 65),(R Z5743 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1799,(R (R Z6920 u83 83) u92 92),Z1799,Z1799⟩,(R u102 (R u86 Z2799 86) 102),Z3810⟩,⟨⟨(R u79 Z660 79),(R Z5870 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2029,Z7422,Z2029,Z2029⟩,Z3100,(R (R Z4564 u42 42) u106 106)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z6311,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2293,Z7688,Z2293,Z2293⟩,(R u127 Z3258 127),Z4989⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5508 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1510,(R Z6592 u116 116),Z1510,Z1510⟩,(R u49 Z2544 49),Z3639⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5773 u42 42) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u68 Z1848 68),Z7030,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u49 Z2929 49),Z3860⟩,⟨⟨Z714,Z6082,Z714,Z714⟩,⟨(R Z2130 u106 106),Z7578,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3152 127),Z4696⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z6428,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2345,Z7754,Z2345,Z2345⟩,(R u127 Z3296 127),(R (R Z5040 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5151,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z6475 u92 92),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,Z2390,Z3434⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z5660 u96 96) u120 120),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1630 u24 24),Z6672,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2658,Z3706⟩,⟨⟨Z581,Z5834,Z581,Z581⟩,⟨(R u102 Z1906 102),(R Z7117 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R (R Z3016 u90 90) u106 106),Z4052⟩,⟨⟨(R u79 Z745 79),Z6138,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2241,(R (R Z7640 u92 92) u116 116),Z2241,Z2241⟩,Z3221,(R (R (R Z4831 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5187 u120 120),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u26 Z1397 26),Z6512,(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R Z2478 u40 40),Z3498⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5727 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u102 Z1750 102),Z6699,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u113 Z2745 113),Z3760⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u102 Z1975 102),Z7144,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3068,(R Z4364 u87 87)⟩,⟨⟨(R u15 Z763 15),Z6168,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2275,(R Z7665 u92 92),Z2275,Z2275⟩,(R u63 Z3244 63),(R Z4899 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5484 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1491,Z6562,Z1491,Z1491⟩,(R u113 Z2527 113),Z3613⟩,⟨⟨(R u65 Z449 65),(R Z5749 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1812,(R Z6972 u92 92),Z1812,Z1812⟩,(R u63 Z2815 63),Z3823⟩,⟨⟨Z686,Z6030,Z686,Z686⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z7432 u92 92),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,(R Z3120 u92 92),Z4644⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6331,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2301,Z7696,Z2301,Z2301⟩,(R u63 Z3265 63),(R Z5008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5604 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1519 26),Z6608,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u49 (R u18 Z2548 18) 49),Z3645⟩,⟨⟨Z512,Z5777,Z512,Z512⟩,⟨(R u104 Z1855 104),Z7069,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u113 Z2946 113),Z3866⟩,⟨⟨Z719,(R Z6091 u116 116),Z719,Z719⟩,⟨Z2135,Z7591,Z2135,Z2135⟩,(R u127 Z3163 127),Z4720⟩,⟨⟨Z1235,(R Z6440 u116 116),Z1235,Z1235⟩,⟨Z2352,Z7768,Z2352,Z2352⟩,Z3320,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5156,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z6483 u92 92) u116 116),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,(R u63 (R u15 Z2411 15) 63),Z3456⟩,⟨⟨Z300,(R (R Z5680 u42 42) u106 106),Z300,Z300⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6679 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2671 u20 20),Z3725⟩,⟨⟨(R Z589 u4 4),(R (R Z5839 u42 42) u106 106),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z7122,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u63 Z3024 63),(R (R Z4096 u42 42) u106 106)⟩,⟨⟨(R u79 Z749 79),Z6148,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2249,(R Z7646 u92 92),Z2249,Z2249⟩,Z3226,(R (R Z4855 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1404,Z6535,Z1404,Z1404⟩,(R u104 Z2498 104),Z3536⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1765,(R Z6706 u116 116),Z1765,Z1765⟩,(R (R Z2778 u22 22) u38 38),Z3764⟩,⟨⟨(R u79 Z645 79),(R Z5857 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1999 u40 40),Z7172,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3086,Z4452⟩,⟨⟨(R u15 Z767 15),(R Z6256 u83 83),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2285,(R (R Z7679 u92 92) u116 116),Z2285,Z2285⟩,(R u127 Z3250 127),(R (R Z4914 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1497,Z6567,Z1497,Z1497⟩,(R u113 Z2531 113),Z3617⟩,⟨⟨Z459,(R (R Z5761 u42 42) u106 106),Z459,Z459⟩,⟨Z1817,(R Z6978 u92 92),Z1817,Z1817⟩,(R (R Z2855 u87 87) u120 120),Z3829⟩,⟨⟨Z691,(R Z6055 u92 92),Z691,Z691⟩,⟨(R Z2105 u42 42),(R Z7568 u92 92),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3124,(R (R Z4659 u42 42) u106 106)⟩,⟨⟨(R Z1075 u87 87),Z6344,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2327,(R Z7709 u116 116),Z2327,Z2327⟩,(R u63 Z3269 63),Z5015⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5633 u42 42) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1536,Z6615,Z1536,Z1536⟩,(R u113 Z2572 113),Z3660⟩,⟨⟨(R u15 Z531 15),Z5784,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1871,Z7097,Z1871,Z1871⟩,(R u113 Z2955 113),Z3876⟩,⟨⟨Z723,Z6100,Z723,Z723⟩,⟨Z2203,Z7604,Z2203,Z2203⟩,Z3177,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨Z1280,(R Z6453 u92 92),Z1280,Z1280⟩,⟨(R (R Z2370 u38 38) u42 42),Z7817,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3325,(R (R Z5120 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5173 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,(R Z6488 u92 92),Z1341,Z1341⟩,(R u127 (R u79 Z2437 79) 127),Z3465⟩,⟨⟨(R u15 Z309 15),(R (R Z5692 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6684,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2712 49),Z3742⟩,⟨⟨Z595,(R (R Z5843 u42 42) u106 106),Z595,Z595⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7128,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u127 Z3049 127),Z4116⟩,⟨⟨(R u79 Z753 79),Z6154,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2259,(R Z7650 u92 92),Z2259,Z2259⟩,(R u63 Z3232 63),(R (R (R Z4876 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1413,Z6547,Z1413,Z1413⟩,(R u49 Z2510 49),Z3575⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1789,(R Z6889 u92 92),Z1789,Z1789⟩,(R u102 (R u86 Z2789 86) 102),Z3773⟩,⟨⟨(R u79 Z656 79),(R Z5863 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z2006 104),(R (R Z7341 u83 83) u92 92),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3094,Z4506⟩,⟨⟨(R u79 Z791 79),(R (R Z6283 u83 83) u116 116),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2289 u106 106),(R Z7683 u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 Z3254 127),Z4981⟩⟩,⟨⟨⟨Z194,(R (R Z5496 u87 87) u120 120),Z194,Z194⟩,⟨Z1503,Z6583,Z1503,Z1503⟩,(R u113 Z2540 113),Z3632⟩,⟨⟨Z486,(R (R Z5769 u42 42) u106 106),Z486,Z486⟩,⟨Z1826,(R Z6989 u116 116),Z1826,Z1826⟩,(R (R Z2884 u24 24) u40 40),Z3847⟩,⟨⟨Z703,Z6063,Z703,Z703⟩,⟨Z2121,(R Z7574 u92 92),Z2121,Z2121⟩,(R u63 Z3137 63),(R (R Z4668 u42 42) u106 106)⟩,⟨⟨(R u86 Z1110 86),Z6411,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2341,Z7729,Z2341,Z2341⟩,(R u63 Z3273 63),(R (R Z5036 u42 42) u106 106)⟩⟩,⟨⟨⟨Z249,(R (R Z5637 u42 42) u106 106),Z249,Z249⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6624,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2594,Z3666⟩,⟨⟨(R u79 Z545 79),(R (R Z5818 u42 42) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1893 u38 38),(R Z7104 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u26 Z2978 26),Z3881⟩,⟨⟨(R u15 Z731 15),(R Z6123 u92 92),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2219,Z7629,Z2219,Z2219⟩,Z3197,(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R Z1286 u90 90),(R Z6460 u92 92),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2376 102),(R Z7847 u116 116),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3375,Z5134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5146 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z6472 u92 92),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,Z2384,Z3397⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z5656 u42 42) u96 96) u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1627 u24 24),(R Z6663 u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2634 113),Z3697⟩,⟨⟨(R u79 Z557 79),Z5824,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1900 102),(R Z7114 u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z3013 u90 90),(R (R (R Z4022 u42 42) u72 72) u106 106)⟩,⟨⟨(R u79 Z742 79),Z6132,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2237,(R Z7637 u92 92),Z2237,Z2237⟩,Z3210,(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5179,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1390 u92 92),Z6496,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2470,Z3493⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5715 u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6695,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u113 Z2738 113),Z3756⟩,⟨⟨(R u68 Z609 68),(R (R Z5848 u42 42) u106 106),(R u68 Z609 68),(R u68 Z609 68)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z7136,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u127 Z3061 127),(R (R (R Z4344 u42 42) u87 87) u106 106)⟩,⟨⟨(R u15 Z760 15),Z6162,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2264 u42 42),(R Z7662 u92 92),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u63 Z3239 63),(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5471 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1478,Z6556,Z1478,Z1478⟩,(R u49 (R Z2524 u17 17) 49),Z3595⟩,⟨⟨(R u65 Z441 65),(R Z5745 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1800,(R Z6959 u92 92),Z1800,Z1800⟩,Z2806,Z3813⟩,⟨⟨Z671,(R Z5872 u120 120),Z671,Z671⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z7424 u92 92),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,Z3109,(R (R Z4624 u42 42) u106 106)⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z6312,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2294 u106 106),Z7691,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u127 Z3259 127),(R (R Z4995 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5598 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1512 26),Z6595,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u49 (R u18 Z2545 18) 49),Z3641⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z5774,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u104 Z1849 104),(R Z7035 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u49 Z2932 49),Z3861⟩,⟨⟨Z715,Z6083,Z715,Z715⟩,⟨(R Z2131 u106 106),Z7584,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3153 127),Z4704⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z6430,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2347,Z7759,Z2347,Z2347⟩,(R (R Z3316 u96 96) u120 120),Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5152,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1300 26),(R Z6476 u92 92),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u102 Z2394 102),Z3437⟩,⟨⟨(R u86 Z290 86),(R Z5661 u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1631 u24 24),Z6675,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2664,Z3716⟩,⟨⟨(R Z586 u4 4),(R Z5836 u120 120),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1911,Z7118,Z1911,Z1911⟩,(R (R Z3017 u90 90) u106 106),Z4072⟩,⟨⟨(R u79 Z746 79),Z6139,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2242,(R Z7642 u92 92),Z2242,Z2242⟩,Z3222,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5189,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1398 26),Z6514,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R Z2479 u40 40),Z3517⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z5728 u96 96),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R u102 Z1751 102),Z6700,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2753,Z3761⟩,⟨⟨(R u15 Z621 15),(R (R Z5852 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1977,Z7151,Z1977,Z1977⟩,Z3071,Z4422⟩,⟨⟨(R u15 Z764 15),(R Z6244 u83 83),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2276,(R Z7666 u92 92),Z2276,Z2276⟩,(R u63 Z3247 63),(R Z4900 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5487 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1494,Z6563,Z1494,Z1494⟩,(R u113 Z2528 113),Z3614⟩,⟨⟨(R u65 Z450 65),(R (R Z5750 u96 96) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1813,(R Z6974 u92 92),Z1813,Z1813⟩,(R u63 Z2826 63),Z3826⟩,⟨⟨Z688,Z6031,Z688,Z688⟩,⟨Z2083,Z7482,Z2083,Z2083⟩,(R (R Z3121 u92 92) u116 116),(R (R Z4651 u42 42) u106 106)⟩,⟨⟨(R u86 Z1057 86),Z6335,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2318,Z7700,Z2318,Z2318⟩,(R u63 Z3266 63),(R (R Z5009 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5605 u96 96) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1524 u22 22),Z6610,(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R u49 Z2549 49),Z3647⟩,⟨⟨(R u15 Z518 15),Z5779,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z7072,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u113 Z2947 113),Z3868⟩,⟨⟨Z720,(R Z6092 u116 116),Z720,Z720⟩,⟨Z2189,(R Z7594 u116 116),Z2189,Z2189⟩,(R u127 Z3164 127),(R Z4724 u120 120)⟩,⟨⟨(R u26 Z1236 26),Z6444,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2358,Z7787,Z2358,Z2358⟩,Z3321,(R Z5054 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5165 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z6484 u92 92) u116 116),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,(R u63 (R u15 Z2417 15) 63),Z3458⟩,⟨⟨(R u15 Z302 15),(R (R Z5688 u42 42) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6680 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2700,Z3726⟩,⟨⟨(R Z590 u4 4),(R (R (R Z5840 u42 42) u106 106) u120 120),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z7124,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u63 Z3025 63),Z4104⟩,⟨⟨(R u79 Z750 79),Z6150,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2250,(R Z7647 u92 92),Z2250,Z2250⟩,Z3227,(R (R Z4857 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5442 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u26 Z1406 26),Z6536,(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u104 Z2500 104),Z3566⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1770,(R Z6708 u116 116),Z1770,Z1770⟩,(R (R Z2779 u22 22) u38 38),Z3765⟩,⟨⟨(R u79 Z646 79),Z5858,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z2001 u40 40),(R Z7322 u83 83),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3087,Z4464⟩,⟨⟨(R u15 Z768 15),(R Z6260 u83 83),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2286,(R Z7680 u92 92),Z2286,Z2286⟩,(R u127 Z3251 127),Z4917⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1499,Z6568,Z1499,Z1499⟩,(R u113 Z2534 113),Z3618⟩,⟨⟨(R u26 Z465 26),Z5762,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1818,(R (R Z6979 u92 92) u116 116),Z1818,Z1818⟩,Z2860,Z3830⟩,⟨⟨Z694,(R Z6056 u92 92),Z694,Z694⟩,⟨(R Z2107 u42 42),(R Z7569 u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3127 63),(R (R Z4660 u42 42) u106 106)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z6404 u92 92),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2328,(R Z7724 u116 116),Z2328,Z2328⟩,(R u63 Z3270 63),Z5017⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5634 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1546 86),Z6616,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u113 Z2573 113),Z3661⟩,⟨⟨(R u79 Z539 79),Z5785,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1885,Z7098,Z1885,Z1885⟩,(R u113 Z2956 113),Z3878⟩,⟨⟨(R u15 Z727 15),(R Z6108 u83 83),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2212,Z7611,Z2212,Z2212⟩,Z3194,(R (R (R Z4744 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1282 u90 90),(R Z6455 u92 92),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2372 u38 38),(R Z7843 u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3326,Z5123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5174 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1364,(R Z6490 u92 92),Z1364,Z1364⟩,(R u127 (R u79 Z2443 79) 127),Z3467⟩,⟨⟨(R u15 Z318 15),(R Z5699 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6686,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2717 49),Z3745⟩,⟨⟨(R u68 Z600 68),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7132,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u127 Z3050 127),Z4120⟩,⟨⟨(R u79 Z754 79),Z6155,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2260,(R Z7651 u92 92),Z2260,Z2260⟩,(R u63 Z3233 63),(R Z4879 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5458 u87 87) u96 96),Z88,Z88⟩,⟨Z1447,Z6548,Z1447,Z1447⟩,(R u49 Z2511 49),Z3578⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1791,Z6890,Z1791,Z1791⟩,(R u102 Z2796 102),Z3774⟩,⟨⟨(R u79 Z657 79),Z5864,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z2007 104),(R Z7343 u83 83),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3095,(R (R (R Z4526 u42 42) u96 96) u106 106)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z6292 u83 83),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z2290 u106 106),(R Z7684 u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u127 Z3255 127),(R (R Z4984 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5498 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1504,Z6587,Z1504,Z1504⟩,Z2541,Z3633⟩,⟨⟨Z496,(R (R Z5770 u42 42) u106 106),Z496,Z496⟩,⟨Z1832,Z6996,Z1832,Z1832⟩,Z2912,Z3848⟩,⟨⟨Z704,Z6067,Z704,Z704⟩,⟨Z2122,(R (R Z7575 u92 92) u116 116),Z2122,Z2122⟩,(R u63 Z3139 63),(R (R Z4672 u42 42) u106 106)⟩,⟨⟨(R u86 Z1111 86),Z6412,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2342,(R Z7730 u116 116),Z2342,Z2342⟩,(R u63 Z3274 63),(R (R Z5037 u42 42) u106 106)⟩⟩,⟨⟨⟨Z258,(R Z5640 u120 120),Z258,Z258⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6627,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2597 49),Z3668⟩,⟨⟨(R u79 Z550 79),(R (R Z5819 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1894 u38 38),(R Z7107 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2986 u42 42),Z3883⟩,⟨⟨(R u15 Z734 15),(R Z6124 u92 92),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2224,(R Z7631 u116 116),Z2224,Z2224⟩,Z3199,(R (R (R Z4761 u42 42) u72 72) u106 106)⟩,⟨⟨Z1287,(R Z6462 u92 92),Z1287,Z1287⟩,⟨Z2377,Z7848,Z2377,Z2377⟩,Z3378,Z5136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5147 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z6473 u92 92),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,(R u102 Z2388 102),Z3399⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5657 u96 96),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1628 u24 24),(R Z6664 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z2645 u83 83) u116 116),Z3701⟩,⟨⟨Z562,Z5828,Z562,Z562⟩,⟨(R u102 Z1901 102),(R (R Z7115 u92 92) u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R (R Z3014 u90 90) u106 106),(R (R (R Z4024 u42 42) u72 72) u106 106)⟩,⟨⟨(R u79 Z743 79),Z6135,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2238,(R Z7638 u92 92),Z2238,Z2238⟩,Z3216,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5181,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1392 u83 83) u92 92),Z6499,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,(R Z2475 u40 40),Z3495⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R (R (R Z5725 u42 42) u96 96) u106 106),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R Z1736 u42 42),Z6696,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2739 113),Z3758⟩,⟨⟨(R Z614 u92 92),(R (R Z5849 u42 42) u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u102 Z1968 102),Z7140,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z3062 127),(R Z4352 u87 87)⟩,⟨⟨(R u15 Z761 15),Z6163,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2266 u42 42),(R Z7663 u92 92),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u63 Z3241 63),(R Z4894 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5472 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1479,(R Z6559 u116 116),Z1479,Z1479⟩,(R u113 Z2525 113),Z3596⟩,⟨⟨(R u65 Z446 65),(R (R Z5747 u96 96) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1808,Z6961,Z1808,Z1808⟩,(R u63 Z2808 63),Z3814⟩,⟨⟨Z676,Z5882,Z676,Z676⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z7429 u92 92),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R Z3118 u116 116),Z4628⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6315,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2295,Z7692,Z2295,Z2295⟩,(R u127 Z3263 127),(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1513 26),Z6596,(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u49 Z2546 49),Z3642⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5775,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z7036,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u113 Z2940 113),Z3863⟩,⟨⟨Z716,Z6087,Z716,Z716⟩,⟨(R Z2133 u106 106),Z7587,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3154 127),(R Z4712 u120 120)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),Z6432,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2348,Z7762,Z2348,Z2348⟩,Z3317,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5153,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z6478 u92 92),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,(R Z2397 u106 106),Z3452⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z5665 u42 42) u106 106),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1659,Z6676,Z1659,Z1659⟩,(R Z2669 u20 20),Z3719⟩,⟨⟨(R Z587 u4 4),Z5837,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1923,Z7119,Z1923,Z1923⟩,Z3018,(R Z4080 u96 96)⟩,⟨⟨(R u79 Z747 79),Z6140,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2247,(R Z7643 u92 92),Z2247,Z2247⟩,Z3224,(R (R (R Z4842 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5191 u120 120),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1400,Z6520,Z1400,Z1400⟩,(R u104 Z2491 104),Z3524⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R (R Z5729 u96 96) u120 120),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R u102 Z1757 102),(R Z6703 u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R Z2776 u22 22) u38 38),Z3762⟩,⟨⟨(R u15 Z622 15),Z5853,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1990,(R Z7164 u116 116),Z1990,Z1990⟩,Z3079,(R Z4428 u96 96)⟩,⟨⟨(R u15 Z765 15),(R (R Z6248 u83 83) u92 92),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2277,(R Z7673 u92 92),Z2277,Z2277⟩,(R u127 Z3248 127),(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R (R Z5488 u42 42) u87 87) u106 106),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1495,Z6564,Z1495,Z1495⟩,(R u113 Z2529 113),Z3615⟩,⟨⟨(R u65 Z452 65),(R (R Z5751 u96 96) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1814,(R Z6976 u92 92),Z1814,Z1814⟩,(R u127 Z2846 127),Z3827⟩,⟨⟨Z689,Z6032,Z689,Z689⟩,⟨Z2096,Z7488,Z2096,Z2096⟩,(R (R Z3122 u92 92) u116 116),(R (R Z4652 u42 42) u106 106)⟩,⟨⟨(R u86 Z1058 86),Z6336,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2319,(R Z7702 u116 116),Z2319,Z2319⟩,(R u63 Z3267 63),(R Z5010 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5606 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1534 86),Z6611,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u49 (R u18 Z2550 18) 49),Z3649⟩,⟨⟨(R u15 Z519 15),Z5781,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u68 Z1859 68),Z7081,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u113 Z2952 113),Z3874⟩,⟨⟨Z721,Z6095,Z721,Z721⟩,⟨Z2191,Z7595,Z2191,Z2191⟩,(R u127 Z3165 127),Z4732⟩,⟨⟨(R u26 Z1242 26),Z6448,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2364,Z7796,Z2364,Z2364⟩,Z3322,(R (R (R Z5095 u42 42) u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5168,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z6486 u92 92),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,(R u63 (R u15 Z2420 15) 63),Z3462⟩,⟨⟨(R u15 Z305 15),(R (R Z5689 u42 42) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6682,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2706 49),Z3729⟩,⟨⟨(R Z591 u4 4),(R (R Z5841 u42 42) u106 106),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7126,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u63 Z3037 63),Z4108⟩,⟨⟨(R u79 Z751 79),Z6151,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2251,(R Z7648 u92 92),Z2251,Z2251⟩,Z3228,(R Z4862 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5447 u42 42) u87 87) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1407 26),Z6539,(R u26 Z1407 26),(R u26 Z1407 26)⟩,Z2503,Z3572⟩,⟨⟨(R u1 Z421 1),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1783,Z6711,Z1783,Z1783⟩,(R u102 Z2787 102),Z3769⟩,⟨⟨(R u79 Z647 79),(R Z5860 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2002 u40 40),(R (R Z7333 u83 83) u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3091,(R (R Z4488 u42 42) u106 106)⟩,⟨⟨(R u79 Z785 79),(R Z6263 u83 83),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2287,(R Z7681 u92 92),Z2287,Z2287⟩,(R u127 Z3252 127),(R (R (R Z4959 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R (R (R Z5492 u42 42) u87 87) u106 106),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1500,Z6571,Z1500,Z1500⟩,(R u113 Z2537 113),Z3619⟩,⟨⟨(R u26 Z471 26),Z5763,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1820,(R Z6980 u92 92),Z1820,Z1820⟩,Z2870,Z3831⟩,⟨⟨Z695,Z6059,Z695,Z695⟩,⟨(R Z2108 u42 42),(R Z7572 u92 92),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3128 63),(R (R (R Z4662 u42 42) u106 106) u120 120)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z6408,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2338,Z7725,Z2338,Z2338⟩,(R u63 Z3271 63),Z5019⟩⟩,⟨⟨⟨Z244,(R (R (R Z5635 u42 42) u106 106) u120 120),Z244,Z244⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6619 u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u113 Z2575 113),Z3663⟩,⟨⟨(R u79 Z543 79),(R Z5786 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1886,Z7101,Z1886,Z1886⟩,(R u113 Z2958 113),Z3879⟩,⟨⟨(R u15 Z728 15),Z6112,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2214,Z7622,Z2214,Z2214⟩,Z3195,(R Z4747 u72 72)⟩,⟨⟨(R Z1283 u90 90),(R Z6456 u92 92),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2373 u38 38) u42 42),Z7845,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3327,(R Z5127 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1383,(R Z6492 u92 92),Z1383,Z1383⟩,(R u127 (R u79 Z2446 79) 127),Z3488⟩,⟨⟨(R u15 Z320 15),Z5704,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6688,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2719 49),Z3746⟩,⟨⟨(R u68 Z602 68),(R (R Z5845 u42 42) u106 106),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7133,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u127 Z3051 127),(R (R Z4164 u42 42) u106 106)⟩,⟨⟨(R u79 Z755 79),Z6156,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2261,(R Z7655 u92 92),Z2261,Z2261⟩,(R u63 Z3235 63),(R (R (R Z4885 u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1452,Z6551,Z1452,Z1452⟩,(R u49 Z2514 49),Z3579⟩,⟨⟨(R u65 Z434 65),(R (R Z5740 u96 96) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1796,Z6891,Z1796,Z1796⟩,(R u86 Z2797 86),Z3794⟩,⟨⟨(R u79 Z658 79),(R Z5867 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z2009 104),(R Z7397 u83 83),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3096,(R (R (R Z4528 u42 42) u96 96) u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6300,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2291 u106 106),(R (R Z7685 u92 92) u116 116),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u127 Z3256 127),Z4987⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5504 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1506 26),Z6588,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u49 Z2542 49),Z3635⟩,⟨⟨(R Z506 u90 90),(R (R (R Z5771 u42 42) u106 106) u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1840 u4 4) u40 40),Z7004,(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,(R u49 Z2920 49),Z3854⟩,⟨⟨Z708,Z6071,Z708,Z708⟩,⟨Z2125,(R Z7576 u92 92),Z2125,Z2125⟩,(R u63 Z3140 63),Z4676⟩,⟨⟨(R u86 Z1112 86),Z6415,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2343,Z7732,Z2343,Z2343⟩,(R u127 Z3291 127),(R (R Z5038 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5643,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6628,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2598 49),Z3670⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5820 u42 42) u106 106) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1896 u38 38),(R Z7108 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2992,Z3885⟩,⟨⟨(R u15 Z735 15),Z6128,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2229,Z7632,Z2229,Z2229⟩,Z3200,(R Z4763 u72 72)⟩,⟨⟨(R u26 (R u18 Z1290 18) 26),(R Z6463 u92 92),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2378,(R Z7850 u116 116),Z2378,Z2378⟩,Z3380,Z5137⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18907 ok18907)
