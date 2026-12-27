import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s37708 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 1062942981688213542) (lf 90117)) (node (lf 29139809902597) (lf 7600761199080276983824) (lf 29139809902597) (lf 29139809902597)) (node (lf 11806492703664705601568) (lf 8265042170506912530496) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 127556905664607) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3416479) (lf 909835988728594488) (lf 10403029131)) (node (lf 15906152589) (lf 9150593946049359642640) (lf 15906152589) (lf 15906152589)) (node (lf 7449731143) (lf 105015977697340) (lf 7449731143) (lf 7449731143)) (node (lf 13724936101522781798452) (lf 747672310840082440) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312403) (lf 102265520603176) (lf 10537312403) (lf 10537312403)) (node (lf 93089501971846011145191444) (lf 1135006070465789992) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 738671709124853780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 828760197366743090) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 1080966176089964602) (lf 103914386186389) (lf 103914386186389)) (node (lf 136902151184565) (lf 8265006135112823734324) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990887) (lf 1099000915765919782) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 1062958373643272212) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597579) (lf 3195205) (lf 990895283255083046) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 7379481334988652527632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858438) (lf 9298239982621621616704) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1957999) (lf 14765514840) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 819744752043212816) (lf 909835988997029948) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 7896017197248293535772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302198289) (lf 891817738707189768) (lf 5302198289) (lf 5302198289)) (node (lf 16980549813) (lf 990895281241817096) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 5838921751) (lf 5838921751)) (node (lf 101716973625493) (lf 1135012667535654952) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003542139083) (lf 120959098060820) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 103363488972860) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270363) (lf 963880277192015907) (lf 270363) (lf 270363)) (node (lf 138001260109979) (lf 9150593965840568942644) (lf 138001260109979) (lf 138001260109979)) (node (lf 827429) (lf 122610311905330) (lf 827429) (lf 827429)) (node (lf 17248952513) (lf 9002758795676143108132) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 738671712145571973) (lf 3490139) (lf 1099008062859935786) (lf 738671712145571973)) (node (lf 57728185999397) (lf 8855256889685120040976) (lf 57728185999397) (lf 57728185999397)) (node (lf 598087) (lf 9150666034429723279432) (lf 598087) (lf 598087)) (node (lf 7584211049) (lf 134156257230943) (lf 7584211049) (lf 7584211049))) (node (node (lf 1224996691971784712) (lf 1116982327450206224) (lf 1098999267974873148) (lf 1224996691971784712)) (node (lf 100617462112403) (lf 8265006121918684200988) (lf 100617462112403) (lf 100617462112403)) (node (lf 1522279352254513235) (lf 90169349496868) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 9150697582724241866934) (lf 747678911399510036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416360585) (lf 900827139937992756) (lf 12416360585) (lf 12416360585)) (node (lf 93696104730989123407855638) (lf 1117012562409111592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 891802892548751396) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345000124) (lf 134156257427572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826971) (lf 1135020368882270286) (lf 1826971) (lf 1826971)) (node (lf 68723839311901) (lf 8855401025763917086774) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 129754720886840) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 990893084097576996) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1098989371699134514) (lf 1122313)) (node (lf 15771984011) (lf 8265042144118633463824) (lf 15771984011) (lf 15771984011)) (node (lf 15570903238) (lf 9150566962934502342742) (lf 15570903238) (lf 15570903238)) (node (lf 16577896691) (lf 1062930885046861832) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 900827138327379996) (lf 134156257935476) (lf 12013707411)) (node (lf 33538661834789) (lf 8855401011470265925660) (lf 33538661834789) (lf 33538661834789)) (node (lf 134155184259220) (lf 12818939992) (lf 134155184259220) (lf 134155184259220)) (node (lf 136905641238713) (lf 120957286055972) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550643867) (lf 981884785264377910) (lf 12550643867) (lf 12550643867)) (node (lf 31339772813353) (lf 8265069182209072152622) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709958095008) (lf 129753378709540) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105583) (lf 6789203541226405904404) (lf 2105583) (lf 2105583))) (node (node (lf 15100813469) (lf 1117015863829921888) (lf 15100813469) (lf 15100813469)) (node (lf 12685058205) (lf 8855337977568157040698) (lf 12685058205) (lf 12685058205)) (node (lf 136905372803303) (lf 1004418178912763974) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 945866983428735012) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 9518673074317735018500) (lf 3391803) (lf 8560090982201348735014) (lf 9518673074317735018500)) (node (lf 10773348921001831055364) (lf 9297861653864642740240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17248559293) (lf 8043708263219759530048) (lf 17248559293) (lf 17248559293)) (node (lf 16040943787) (lf 134153976143988) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3539325) (lf 1044946176573243448) (lf 13624270987)) (node (lf 25841409253391) (lf 810733698323644444) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 122604942852104) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320629) (lf 9002758780282980319240) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925139) (lf 117660831105064) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447603) (lf 1008906378532012072) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769417) (lf 860285395295158292) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315707) (lf 1098976175009464370) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638229) (lf 1135014320964337722) (lf 103914654638229) (lf 103914654638229)) (node (lf 1531963) (lf 7600959377255090946100) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 860288695843356722) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 1098959680724205588) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 129755929428006) (lf 1409359877)) (node (lf 819750800901554310) (lf 7084360451406527102992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 8855365006862502707272) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 127558314950744) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 900809545336029200) (lf 1062958376327626812) (lf 5301985295)) (node (lf 1581201) (lf 9297969746852769595420) (lf 1581201) (lf 1581201)) (node (lf 794697) (lf 1004418174752014344) (lf 794697) (lf 794697)) (node (lf 8121147479) (lf 891787498916200456) (lf 8121147479) (lf 8121147479))) (node (node (lf 1499287) (lf 963865988708352046) (lf 1499287) (lf 1499287)) (node (lf 134702859460757) (lf 1008916274136809512) (lf 134702859460757) (lf 134702859460757)) (node (lf 120410684874907) (lf 129752304967700) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067049149) (lf 111063963107398) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221199) (lf 1008916278633300040) (lf 221199) (lf 221199)) (node (lf 9224227824150620029082) (lf 9298276004821570879540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 860290895269298232) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 6789203550022498926628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 828760193877082162) (lf 4764917767)) (node (lf 10920940896786378440712) (lf 7600896307069098344464) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7047028807) (lf 8265105228598277226574) (lf 7047028807) (lf 7047028807)) (node (lf 16175194349) (lf 747674513084563464) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 89620666974236) (lf 129755929690182) (lf 9731940489)) (node (lf 102816619585683) (lf 8043681221830785957916) (lf 102816619585683) (lf 102816619585683)) (node (lf 16309215443) (lf 105015306977330) (lf 16309215443) (lf 16309215443)) (node (lf 66528306077753) (lf 945837295004172308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101165808402580) (lf 1008905283517022260) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802102669491) (lf 1117024657037197352) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 945860936114782244) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 6936714443421567451156) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 1080981571400237142) (lf 1564815) (lf 1564815)) (node (lf 106115557187741) (lf 9150593966940080570422) (lf 106115557187741) (lf 106115557187741)) (node (lf 15503777959) (lf 891817742196850748) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 7305757420083579682852) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605864921497911300) (lf 3342709) (lf 1098976173398622258) (lf 79791760605864921497911300)) (node (lf 1548459) (lf 7896134284241535614992) (lf 1548459) (lf 1548459)) (node (lf 127556839325832) (lf 9298167937122211463254) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577880275) (lf 6567779555349635563528) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 1099008067020685416) (lf 12013756563)) (node (lf 64324987412517) (lf 9298167905236374257692) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 14765097055) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284664) (lf 801732002532704294) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136297) (lf 6863008549512073887796) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 1004400584578973734) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 801722103438393364) (lf 2056431) (lf 2056431))) (node (node (lf 15100813457) (lf 1117024659922944112) (lf 15100813457) (lf 15100813457)) (node (lf 532543) (lf 8855364999165921312826) (lf 532543) (lf 532543)) (node (lf 132506789388489) (lf 1044943978019749958) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424553) (lf 1044925280483475492) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 909828290939125798) (lf 1335429)) (node (lf 15369412773) (lf 864770297587630096) (lf 15369412773) (lf 15369412773)) (node (lf 1630403) (lf 9298086860234290741312) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 1044950575089516626) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 129754720829496) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 900805692213231644) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 1004392885984198664) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028069) (lf 1062947377721524232) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925125) (lf 131952334995496) (lf 12147925125) (lf 12147925125)) (node (lf 103915996995733) (lf 900822184887795752) (lf 103915996995733) (lf 103915996995733)) (node (lf 1549304248956297288) (lf 1004406080929234964) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9298289549712696230074) (lf 101164465717304) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730837) (lf 981890282822516800) (lf 121508719730837) (lf 121508719730837)) (node (lf 94905178124558541550665754) (lf 9298059832039456702516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1597603) (lf 1004411580500721714) (lf 1597603) (lf 1597603)) (node (lf 17249050873) (lf 6272640672762163413028) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 172037) (lf 3162451) (lf 1062977066549182502) (lf 172037)) (node (lf 8486322024707295297670) (lf 8043591143241168617488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393151111) (lf 9298122893429356281928) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 134153237332056) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 963859940119330832) (lf 129755929608252) (lf 13892722831)) (node (lf 131954281660560) (lf 7379535384781250838556) (lf 131954281660560) (lf 131954281660560)) (node (lf 794641) (lf 129755190984712) (lf 794641) (lf 794641)) (node (lf 16712130791) (lf 1044909887320686600) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 1080959579020197934) (lf 12282159239) (lf 12282159239)) (node (lf 9002857885867424759956) (lf 1008919572671741992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029609626) (lf 1004393987374891044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 15839346828) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 1117002671837872200) (lf 1319067) (lf 1319067)) (node (lf 35738222026805) (lf 9150449851752004452406) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 1004418177973239864) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 801730899531415588) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 846774592386596914) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 7600923328666862616592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 598025) (lf 8855419053356566134862) (lf 598025) (lf 598025)) (node (lf 17248952553) (lf 111060070760456) (lf 17248952553) (lf 17248952553))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1062977068696666182) (lf 1204243)) (node (lf 8929043885775664726162) (lf 9298059818845317169180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 105015978065980) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955258445950943288) (lf 747687707492532260) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 1135014320561684532) (lf 1269787) (lf 1269787)) (node (lf 135801968418983) (lf 7084360467899201519662) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 122606553071652) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 1062939681945321492) (lf 1007727) (lf 1007727))) (node (node (lf 4362346525) (lf 1008926174237950042) (lf 4362346525) (lf 4362346525)) (node (lf 12685107357) (lf 7379562422871689527354) (lf 12685107357) (lf 12685107357)) (node (lf 62129454227497) (lf 1004418178241675324) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440925) (lf 990895283120865316) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110510650499207) (lf 3424633) (lf 7305757431078695960632) (lf 110510650499207)) (node (lf 15906201741) (lf 9150512881256066826256) (lf 15906201741) (lf 15906201741)) (node (lf 129206509461643) (lf 9298167939321234718810) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 990882087102087176) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 1220629) (lf 1220629)) (node (lf 64325524332597) (lf 819754091852234792) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038389123694614) (lf 127558315245672) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056315) (lf 91268861067302) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 1286173) (lf 1286173)) (node (lf 66524816023593) (lf 7084387492795500675124) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 122609103847462) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 6936804515414115024916) (lf 2023647) (lf 2023647))) (node (node (lf 319523) (lf 1135043456478969976) (lf 319523) (lf 319523)) (node (lf 1581247) (lf 8265123232001670463546) (lf 1581247) (lf 1581247)) (node (lf 1117024664621465828) (lf 1098987173548294214) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 1098999266364260388) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1062950678269722662) (lf 1335431)) (node (lf 25841275035655) (lf 1080943082922639376) (lf 25841275035655) (lf 25841275035655)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 129756465717330) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537279629) (lf 783715955024183312) (lf 1098999267706437688) (lf 10537279629)) (node (lf 11745419407) (lf 6715425576528734748700) (lf 11745419407) (lf 11745419407)) (node (lf 925775) (lf 1004400582565707784) (lf 925775) (lf 925775)) (node (lf 136905641205941) (lf 8560117987306438590472) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147990677) (lf 810743601377476654) (lf 12147990677) (lf 12147990677)) (node (lf 134702322573461) (lf 900825483422728232) (lf 134702322573461) (lf 134702322573461)) (node (lf 1558312547588464666) (lf 945860935041040404) (lf 1558312547588464666) (lf 1558312547588464666)) (node (lf 14020102025499227619388) (lf 1098979473544347704) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8117414157133615939732) (lf 1080971125838446656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399583387) (lf 8265123228703135580212) (lf 103916399583387) (lf 103916399583387)) (node (lf 860261) (lf 105015306551346) (lf 860261) (lf 860261)) (node (lf 17249018097) (lf 747687704002871332) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 1062947380003225642) (lf 11074084997)) (node (lf 31338833174537) (lf 9297969740255699828752) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 9298140907827865796680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 129757942898792) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 1008895936393117712) (lf 1044938474623008828) (lf 13892706439)) (node (lf 63225878470707) (lf 9150422815860589019164) (lf 63225878470707) (lf 63225878470707)) (node (lf 7583899665) (lf 105013293711380) (lf 7583899665) (lf 7583899665)) (node (lf 16577880247) (lf 1062977064535916552) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416376981) (lf 1135002774548742190) (lf 12416376981) (lf 12416376981)) (node (lf 1499191) (lf 1117010363385823272) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 1004403882979688484) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 127552744915032) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826977) (lf 1008919579315667022) (lf 1826977) (lf 1826977)) (node (lf 68723570860085) (lf 8265069186607118663734) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040927463) (lf 120958627864632) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 9002812838871671652388) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 9002857882564526833714) (lf 11208417415)) (node (lf 11745452171) (lf 9298023783451228373008) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 9298167932724164952142) (lf 7047159881) (lf 7047159881)) (node (lf 8255348851) (lf 6051198663690790535176) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422740499) (lf 837759151358033948) (lf 127556905664600) (lf 3422740499)) (node (lf 33538930286643) (lf 8855364982673246896156) (lf 33538930286643) (lf 33538930286643)) (node (lf 16443400341) (lf 14966931596) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554745) (lf 891802895568650276) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107144219) (lf 900819991971561526) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651826838) (lf 9298023799943902789678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 1044940127917113380) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 8560036929110215540756) (lf 909407) (lf 909407))) (node (node (lf 6510092321) (lf 1135026963804553306) (lf 6510092321) (lf 6510092321)) (node (lf 139101174472885) (lf 8855301948771138011194) (lf 139101174472885) (lf 139101174472885)) (node (lf 66527500509225) (lf 1044940129527726140) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408159) (lf 909835987386417188) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13490069641) (lf 3187075) (lf 990895284463042616) (lf 13490069641)) (node (lf 1548429) (lf 8855401004873196158992) (lf 1548429) (lf 1548429)) (node (lf 1053955576127045770) (lf 9298276037806919712880) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867061) (lf 6272640657369000624136) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243022086335799314) (lf 1135014318951071772) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 33538661720085) (lf 927840484519739432) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 134153237528692) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 1098969577939697702) (lf 8389615675) (lf 8389615675))) (node (node (lf 1279055281669775386) (lf 927843788759089210) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12953526455) (lf 9297996781644673400884) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 1044926379995160614) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 8560136008302017871892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1368227) (lf 6715317483540607893520) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 9298276008120105762874) (lf 1581121) (lf 1581121)) (node (lf 1117024664621449416) (lf 14966931544) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162419) (lf 6567806593440074252326) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 6789203551122010554406) (lf 155653)) (node (lf 55528894308389) (lf 8043483056850111528976) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705568800) (lf 8855337980866691924032) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 127558315753576) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3441021) (lf 8560181064089500958776) (lf 11476770955)) (node (lf 15906349197) (lf 9298167898639304491024) (lf 15906349197) (lf 15906349197)) (node (lf 131405532717255) (lf 127556167467103) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250566708) (lf 990883186613731336) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147925139) (lf 105564055535656) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 864791188308672552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348809) (lf 1004392886789505044) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599003) (lf 846774595876257842) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 1116994973108994106) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622837) (lf 8855301945472603127860) (lf 16711622837) (lf 16711622837)) (node (lf 1892547) (lf 891817740988891178) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 111060607238164) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3260741) (lf 8560136018197622521894) (lf 1597587)) (node (lf 100617059360903) (lf 7600842263873569800208) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211393167559) (lf 9298276011418640646208) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211047) (lf 14764728408) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 837759150552727568) (lf 7748524327043827548220) (lf 5301739535)) (node (lf 1581231) (lf 8264952078723155656732) (lf 1581231) (lf 1581231)) (node (lf 7584096335) (lf 1004411577682149384) (lf 7584096335) (lf 7584096335)) (node (lf 16443547829) (lf 8560136001704948105224) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777044238822162438) (lf 900815593925050414) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702591025317) (lf 927851479636181032) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733373595) (lf 120956211945492) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 1044938477039059004) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270359) (lf 963880284506996808) (lf 270359) (lf 270359)) (node (lf 138001260044443) (lf 9298167918430513791028) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906709733) (lf 1044940128856637490) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 6789167521225479897124) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3539291) (lf 6936804531906789441586) (lf 1105927)) (node (lf 57727112224777) (lf 9150404794865009737744) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973286983) (lf 9298239987019668127816) (lf 5973286983) (lf 5973286983)) (node (lf 8657969257) (lf 134156258107508) (lf 8657969257) (lf 8657969257))) (node (node (lf 9731956877) (lf 1116999919636250640) (lf 1062977068025577532) (lf 9731956877)) (node (lf 133602945179827) (lf 8855301932278463594524) (lf 133602945179827) (lf 133602945179827)) (node (lf 1522279351986053138) (lf 122606553497636) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 2039929) (lf 828743704692326420) (lf 2039929) (lf 2039929))) (node (node (lf 12416458889) (lf 927848737702264884) (lf 12416458889) (lf 12416458889)) (node (lf 93696104730989123407757334) (lf 1080987063388209192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 1004411579561197604) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 6125057704176870785044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237135) (lf 981902379597906006) (lf 1237135) (lf 1237135)) (node (lf 68723570810909) (lf 9150548930943806783542) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 129757338861624) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 8560118002699601379364) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 9002956961756329164850) (lf 40134926016521)) (node (lf 102816082649227) (lf 8855337954478412857360) (lf 102816082649227) (lf 102816082649227)) (node (lf 13490503816) (lf 9298140915524447191126) (lf 13490503816) (lf 13490503816)) (node (lf 16846332147) (lf 9002677715489687502856) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 927831143905607708) (lf 1099008065544290386) (lf 14161191059)) (node (lf 33538661834773) (lf 9150548916650155622428) (lf 33538661834773) (lf 33538661834773)) (node (lf 16376283284) (lf 9396019288) (lf 16376283284) (lf 16376283284)) (node (lf 141303956185273) (lf 1044925282899525668) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698127515) (lf 981891933365026870) (lf 14698127515) (lf 14698127515)) (node (lf 66524279136309) (lf 9150548926545760272430) (lf 66524279136309) (lf 66524279136309)) (node (lf 1153045214564941984) (lf 129757338697764) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 6936777493816350752788) (lf 2105567) (lf 2105567))) (node (node (lf 1319057) (lf 1117015865977405536) (lf 1319057) (lf 1319057)) (node (lf 16980091061) (lf 9150485882748046737466) (lf 16980091061) (lf 16980091061)) (node (lf 132506789404873) (lf 108858027212870) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 111061680980004) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 1062947379734790182) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 810727101253877776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953526433) (lf 8265069192104676802624) (lf 12953526433) (lf 12953526433)) (node (lf 16846250187) (lf 134155385520244) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 3359103) (lf 129755929575480) (lf 11476885643)) (node (lf 61026049810471) (lf 819740897712603164) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998051014) (lf 860268901815189512) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549875) (lf 6936741458422261956616) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 119857706909736) (lf 10537312389) (lf 10537312389)) (node (lf 101716973740197) (lf 1116992771199516712) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900407449987498056) (lf 1004400583371014164) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846250203) (lf 846777894411141176) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 900825489529700416) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064487979) (lf 7896107282434980642868) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 860290894866645042) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 1062977065341222932) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 1044926379995103270) (lf 2483101701)) (node (lf 1035927981531652258) (lf 7379508356586416799760) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 9150512912042392404040) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194347) (lf 15839256664) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 900827137522073616) (lf 945866985039347772) (lf 9731956875)) (node (lf 1974465) (lf 7084369465202851627036) (lf 1974465) (lf 1974465)) (node (lf 925769) (lf 74773166751752) (lf 925769) (lf 925769)) (node (lf 8121147447) (lf 8560181037701221892104) (lf 8121147447) (lf 8121147447))) (node (node (lf 1761431) (lf 981880387217866798) (lf 1761431) (lf 1761431)) (node (lf 134702322458773) (lf 1080973869248479272) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675210) (lf 129757338566676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 1098987170125742150) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778267) (lf 1008916280780783688) (lf 778267) (lf 778267)) (node (lf 9224227824150619963546) (lf 7379562420672666271798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676901) (lf 1004406083345154104) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 6936777502612443775012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 8560118010396182773810) (lf 4765048839)) (node (lf 10920940896786378424328) (lf 8043618164838932889616) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333745223) (lf 8855401038958056620110) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194345) (lf 801717708613107720) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 107212853018652) (lf 1098989373041311814) (lf 10805715085)) (node (lf 133603213598867) (lf 8265042150715703230492) (lf 133603213598867) (lf 133603213598867)) (node (lf 14430134419) (lf 122607493021746) (lf 14430134419) (lf 14430134419)) (node (lf 66528305946681) (lf 1044916486806503444) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101165137297544) (lf 1008913530995081268) (lf 101165137297544) (lf 101165137297544)) (node (lf 101717107859607) (lf 1135039055815114792) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 945846088077295652) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 909817294614724628) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 1117010368419266646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139101174472891) (lf 9298167919530025418806) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870068535266164902) (lf 1004411581171810364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277079) (lf 909830489828196388) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205152082650513412) (lf 3252619) (lf 1098999267303784498) (lf 9740205152082650513412)) (node (lf 1400973) (lf 8043708236831480463376) (lf 1400973) (lf 1400973)) (node (lf 15570903176) (lf 9150666042126304673878) (lf 15570903176) (lf 15570903176)) (node (lf 16577880243) (lf 6789140484234552836104) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 1008895937198424092) (lf 14161240211) (lf 14161240211)) (node (lf 64324987412501) (lf 9150666010240467468316) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254355) (lf 14967079052) (lf 65426915254355) (lf 65426915254355)) (node (lf 1121531563521933496) (lf 828753600296976422) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698111115) (lf 1116992774085738550) (lf 14698111115) (lf 14698111115)) (node (lf 35737953542185) (lf 7084369478396991160372) (lf 35737953542185) (lf 35737953542185)) (node (lf 876645) (lf 1004403883113906214) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 8560090972305744085012) (lf 2056415) (lf 2056415))) (node (node (lf 15101075617) (lf 1117024662070427760) (lf 15101075617) (lf 15101075617)) (node (lf 516155) (lf 9298086856935755857978) (lf 516155) (lf 516155)) (node (lf 136904835899593) (lf 1044943972181205062) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457321) (lf 129753378652196) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 828753596807315494) (lf 1597573)) (node (lf 1026919682161262724) (lf 900799095143464976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 8043744292016778559552) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 1044950569250971730) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940491) (lf 3506559) (lf 1098979471933505592) (lf 9731940491)) (node (lf 11745452199) (lf 1080949679992406044) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582645) (lf 9002812823478508863496) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220741) (lf 136350381572136) (lf 1220741) (lf 1220741)) (node (lf 134702859460787) (lf 963872580610506792) (lf 134702859460787) (lf 134702859460787)) (node (lf 1794139) (lf 891817739512496148) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 120958628233272) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730829) (lf 1008911880586788928) (lf 121508719730829) (lf 121508719730829)) (node (lf 94905178124558541550600218) (lf 8265069185507607035956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 122609103945778) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 6567788577942053109796) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 303109) (lf 3195219) (lf 9003056034351061729318) (lf 303109)) (node (lf 31338833174565) (lf 8264952072126085890064) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007486173319) (lf 8265123239698251857992) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943823) (lf 134155384815704) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 963877532305375248) (lf 990907379359563836) (lf 11745222795)) (node (lf 1466419) (lf 7600896313666168111132) (lf 1466419) (lf 1466419)) (node (lf 925713) (lf 129751499661320) (lf 925713) (lf 925713)) (node (lf 16712130775) (lf 129751499603976) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 1080971124630487086) (lf 14429642887) (lf 14429642887)) (node (lf 9002839869819446395028) (lf 1080977167783411752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956382669815962) (lf 860285396368900132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224522429) (lf 129756466085970) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319063) (lf 1135017070347386952) (lf 1319063) (lf 1319063)) (node (lf 35738222026781) (lf 8265042165009354391606) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 105015709204536) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 990889785562644516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 990895284060389426) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 8265006115321614434320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7047159881) (lf 9298140911126400680014) (lf 7047159881) (lf 7047159881)) (node (lf 1153054011731837160) (lf 120955675410440) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1543675923) (lf 878300893853155356) (lf 1099008064738984006) (lf 1543675923)) (node (lf 8929061900174174208146) (lf 7896134290838605381660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 122608164110396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 801730903021076516) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1946378259) (lf 837769597188259894) (lf 1946378259) (lf 1946378259)) (node (lf 7010591510958326464662) (lf 7084387489496965791790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 120959098191908) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 9002749779680795328532) (lf 1007711) (lf 1007711))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 16980091067) (lf 7600923351756606799930) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642313) (lf 105015977639996) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 8560136017098110894116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13490004103) (lf 3449251) (lf 909830491170373688) (lf 13490004103)) (node (lf 1548453) (lf 9298086833846011674640) (lf 1548453) (lf 1548453)) (node (lf 129207314768011) (lf 9150666044325327929434) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224480056519836713138) (lf 8560027915313891016712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465171) (lf 1116982328255512604) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 837768490630152232) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 15839256716) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615731) (lf 120957420273702) (lf 8389615731) (lf 8389615731))) (node (node (lf 10478020867438799962132) (lf 864793393975787578) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115288719541) (lf 7379535397975390371892) (lf 106115288719541) (lf 106115288719541)) (node (lf 13060808272824844976162) (lf 1004418176765280294) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2023615) (lf 1062950677061763092) (lf 2023615) (lf 2023615))) (node (node (lf 352291) (lf 1135043458626453624) (lf 352291) (lf 352291)) (node (lf 1564859) (lf 8855446063959214129210) (lf 1564859) (lf 1564859)) (node (lf 1080992019110461640) (lf 1099000917913403462) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326251) (lf 1062977066414964772) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 9002839861568947552294) (lf 1597575)) (node (lf 56628003282983) (lf 1116971880478474256) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504854519879) (lf 8855446067257749012544) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16980517101) (lf 129757339074642) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537246853) (lf 878297594512916496) (lf 1062977067757142072) (lf 10537246853)) (node (lf 16040452263) (lf 6862999529118679597084) (lf 16040452263) (lf 16040452263)) (node (lf 647185) (lf 860288693024784392) (lf 647185) (lf 647185)) (node (lf 16712114357) (lf 1062950676256456712) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147925125) (lf 878300895061114926) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447589) (lf 1008911876090232872) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510733439179) (lf 1004418175557320724) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711438235534573628) (lf 891816089708183612) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 8117414157133615939724) (lf 1135012670153392192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001394393243) (lf 8855419039062914973748) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047258149) (lf 122607492595762) (lf 7047258149) (lf 7047258149)) (node (lf 17249018081) (lf 990883188492779556) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 8560136020396645777450) (lf 10000375941)) (node (lf 57728185999399) (lf 7379517363785671557136) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 8855446071655795523656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040714415) (lf 129757942186079) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 1008913528579162128) (lf 1098981670956761148) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 9297996768450533867548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7584096273) (lf 81373256474644) (lf 7584096273) (lf 7584096273)) (node (lf 16577781975) (lf 9003056017858387312648) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416376969) (lf 819754099167117364) (lf 12416376969) (lf 12416376969)) (node (lf 31339772796967) (lf 1135024762163740712) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 860290893927120932) (lf 14832853149) (lf 14832853149)) (node (lf 139104127525053) (lf 15838838872) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269911) (lf 1080977171206242382) (lf 1269911) (lf 1269911)) (node (lf 68723570860061) (lf 8855364996966898057270) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 1044940129259290680) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 6936804524210208047140) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 909835988325941298) (lf 13355901063)) (node (lf 15772016811) (lf 7600959357463881646096) (lf 15772016811) (lf 15772016811)) (node (lf 5973286921) (lf 9150666037728258162766) (lf 5973286921) (lf 5973286921)) (node (lf 7852679251) (lf 6124985639985762959368) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 878304192388087836) (lf 15839346776) (lf 5570453523)) (node (lf 31339638579237) (lf 9298086840443081441308) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482261) (lf 115461539856466) (lf 16443482261) (lf 16443482261)) (node (lf 136905775456441) (lf 111061681405988) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107389979) (lf 900827140072210486) (lf 6107389979) (lf 6107389979)) (node (lf 9076653868811560468630) (lf 7600959373956556062766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1044925280483532836) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 1062940781456965652) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319069) (lf 1135026965952036954) (lf 1319069) (lf 1319069)) (node (lf 12953559197) (lf 9150449853951027707962) (lf 12953559197) (lf 12953559197)) (node (lf 108807751488355205487820872) (lf 1098983325056270396) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 7748524313849688014884) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900799099506311300) (lf 3219847) (lf 8560136028093227171896) (lf 900799099506311300)) (node (lf 1941693) (lf 8265123208911926280208) (lf 1941693) (lf 1941693)) (node (lf 1053962173196812426) (lf 122606552866852) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727329300533) (lf 6567788562548890320904) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1243022085866012676) (lf 95668450738216) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 64325524299813) (lf 963869282075574312) (lf 64325524299813) (lf 64325524299813)) (node (lf 999917328870719638) (lf 134149814779999) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332443) (lf 828755799320231978) (lf 8255332443) (lf 8255332443))) (node (node (lf 1279055281468424212) (lf 963877535123947578) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 136902151184567) (lf 7379562419573154644020) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876163) (lf 129755191230502) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 1062952876085051412) (lf 2105473) (lf 2105473))) (node (node (lf 1400995) (lf 6862891436130552741904) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568160) (lf 7600959383852160712768) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 14765604959) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 6936741474914936373286) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 6936777503711955402790) (lf 90119)) (node (lf 10773132748219717271556) (lf 8264843985735028801552) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953559225) (lf 9150485886046581620800) (lf 12953559225) (lf 12953559225)) (node (lf 15906726091) (lf 15839346783) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3473789) (lf 945866984770912312) (lf 13624254603)) (node (lf 1062952877562298508) (lf 9150666003643397701648) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 113813078204559) (lf 15839256671) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 8560036922513145774088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220755) (lf 109962102112296) (lf 1220755) (lf 1220755)) (node (lf 93091568025198314593337364) (lf 900819985864507432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 1004393986301149204) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 1044932979480920114) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730843) (lf 1116999922454822970) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711688377) (lf 9150449850652492824628) (lf 16711688377) (lf 16711688377)) (node (lf 1892515) (lf 105014769680426) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 1044946174157324308) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 1062952877293010982) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 8264925050528321617936) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486189767) (lf 8043708267617806041160) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 127556167467096) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 864780748316999696) (lf 990900782289698876) (lf 5301723147)) (node (lf 1433745) (lf 8855247889082935050268) (lf 1433745) (lf 1433745)) (node (lf 6510206993) (lf 111059801989128) (lf 6510206993) (lf 6510206993)) (node (lf 9298276040563618513076) (lf 1062952875279745032) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237139) (lf 927837191689322542) (lf 1237139) (lf 1237139)) (node (lf 134702591025301) (lf 963880277192015912) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003542139035) (lf 1044940126843371540) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245757) (lf 129754989690940) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778273) (lf 981894680869027912) (lf 778273) (lf 778273)) (node (lf 7010609527555859234970) (lf 9150666023434607001652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 1098983324385181746) (lf 16443580645) (lf 16443580645)) (node (lf 9482761497348356702400) (lf 6936741473815424745508) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 7305739413381651562546) (lf 2617319431)) (node (lf 57728185999369) (lf 7084387473004291375120) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047028807) (lf 9298276015816687157320) (lf 7047028807) (lf 7047028807)) (node (lf 1657395039200723048) (lf 666609719791747080) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956873) (lf 1134996725959720976) (lf 9003056046445689634876) (lf 9731956873)) (node (lf 102816485367955) (lf 9150449837458353291292) (lf 102816485367955) (lf 102816485367955)) (node (lf 1522279352254488594) (lf 105014501670950) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 66528440295513) (lf 846758103201841172) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 828750302433935496) (lf 963877534721294388) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101717107957927) (lf 1117015860944044072) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 111061681037348) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 6567779561946705330196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564823) (lf 1008923975214694486) (lf 1564823) (lf 1564823)) (node (lf 106115557187765) (lf 8265123229802647207990) (lf 106115557187765) (lf 106115557187765)) (node (lf 16577781959) (lf 1098983324787834936) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 1062950678135504932) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061023700435124228) (lf 3277173) (lf 1044932977064869938) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 9150485859658302554128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 127556839325832) (lf 8855446079352376918102) (lf 127556839325832) (lf 127556839325832)) (node (lf 16443662547) (lf 6125057697579801018376) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 963859940924637212) (lf 129757942186072) (lf 12013723795)) (node (lf 64325524299827) (lf 8265123215508996046876) (lf 64325524299827) (lf 64325524299827)) (node (lf 16376365204) (lf 14966423640) (lf 16376365204) (lf 16376365204)) (node (lf 1153058410315284712) (lf 129753379078180) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550627475) (lf 1008906383028650038) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558569) (lf 8265123225404600696878) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564941984) (lf 1098983323445657636) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105535) (lf 7305712375291212873748) (lf 2105535) (lf 2105535))) (node (node (lf 1581217) (lf 1135030262339436640) (lf 1581217) (lf 1581217)) (node (lf 16980091037) (lf 9298059835337991585850) (lf 16980091037) (lf 16980091037)) (node (lf 136904835915977) (lf 122608834773062) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326245) (lf 1044946175231066148) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 9002812839971183280166) (lf 1138821)) (node (lf 10773348927598900822020) (lf 819734300642836496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17248559289) (lf 8855365002464456196160) (lf 17248559289) (lf 17248559289)) (node (lf 16846250155) (lf 115461539430482) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 3383707) (lf 8560235107285029503032) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 837755296490520604) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 999912930287337614) (lf 860277697908342792) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104664576181) (lf 8560054936911655288840) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147990677) (lf 123156241842216) (lf 12147990677) (lf 12147990677)) (node (lf 101716973740181) (lf 1135007169977434152) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549291054346977352) (lf 1004403881905946644) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16846250171) (lf 111063023583288) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 900827140743299136) (lf 121508719763613) (lf 121508719763613)) (node (lf 32439015923739) (lf 8265042163909842763828) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 1004406082942500914) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 9003056024455457079316) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 73733) (lf 3260743) (lf 1098969576328855590) (lf 73733)) (node (lf 1035923583015338118) (lf 7600869285471334072336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520135) (lf 8043744296414825070664) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175194343) (lf 15838470232) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 927831143100301328) (lf 111063291592764) (lf 9731956871)) (node (lf 1974417) (lf 9150404801462079504412) (lf 1974417) (lf 1974417)) (node (lf 598033) (lf 122604674023432) (lf 598033) (lf 598033)) (node (lf 7986667575) (lf 111059801931784) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 12282159251) (lf 12282159251)) (node (lf 6936804533563976614036) (lf 1117002666804314152) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191345281055680184474) (lf 1098983322371915796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 13557137496) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778263) (lf 1080973872671359048) (lf 778263) (lf 778263)) (node (lf 9224227823600260169882) (lf 7896071254737473241142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 1004411580903374904) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 7305712384087305895972) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 1062950679075029042) (lf 9597689991)) (node (lf 1400875) (lf 9297996761853464100880) (lf 1400875) (lf 1400875)) (node (lf 729161) (lf 9150548944137946316878) (lf 729161) (lf 729161)) (node (lf 16175177961) (lf 828739306377379848) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715081) (lf 783715955829489692) (lf 120959567331398) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 8855337961075482624028) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16309248211) (lf 105015709630520) (lf 16309248211) (lf 16309248211)) (node (lf 70926621024345) (lf 129752305336340) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 101165808402568) (lf 1080962877555081268) (lf 101165808402568) (lf 101165808402568)) (node (lf 135802102669479) (lf 1135043453861691432) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 1004418176631062564) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 738671708655091732) (lf 1056863) (lf 1056863))) (node (node (lf 1318945) (lf 1135024764781297750) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 9150666024534118629430) (lf 12685107381) (lf 12685107381)) (node (lf 1908841) (lf 111063291650108) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 7748479277853414228004) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205152083120300036) (lf 3375481) (lf 9003056040948131495986) (lf 9740205152083120300036)) (node (lf 1941675) (lf 8265069165716397735952) (lf 1941675) (lf 1941675)) (node (lf 129207314800843) (lf 8855446081551400173658) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 6936714436824497684488) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 14161436819) (lf 14161436819)) (node (lf 33538930286629) (lf 9298239962830412316700) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587159) (lf 127556167762024) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315186360) (lf 846767998806491174) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698373275) (lf 1116999922186387510) (lf 14698373275) (lf 14698373275)) (node (lf 66524816023605) (lf 7379517383576880857140) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 1004406082137194534) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 1062947378526830612) (lf 2056383) (lf 2056383))) (node (node (lf 1335331) (lf 1135039058432458864) (lf 1335331) (lf 1335331)) (node (lf 516151) (lf 8043744288718243676218) (lf 516151) (lf 516151)) (node (lf 136905372803273) (lf 1044957722384859206) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162411) (lf 1098968476817227812) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 990893084231794726) (lf 1138823)) (node (lf 1368103) (lf 927820693310341136) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 8265105220901695832128) (lf 1728707) (lf 1728707)) (node (lf 16175177963) (lf 1044957723190165586) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246859) (lf 734172510832263184) (lf 1044956072177893432) (lf 10537246859)) (node (lf 11745452175) (lf 1116978477548240924) (lf 11745452175) (lf 11745452175)) (node (lf 647241) (lf 860280996443275272) (lf 647241) (lf 647241)) (node (lf 139104933028021) (lf 6936804508817045258248) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1482901) (lf 136352529055784) (lf 1482901) (lf 1482901)) (node (lf 99517816152213) (lf 1008908577555300392) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275482) (lf 1004411578487455764) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1711438235534573684) (lf 1044936278015803448) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 6936696433977169445004) (lf 1008913531800387648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399648923) (lf 8855364995867386429492) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 945860937054306354) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 6789149506826970382372) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 1099008062591500326) (lf 9463472261)) (node (lf 22542605918217) (lf 8855247882485865283600) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489772093634) (lf 8855419050058031251528) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943791) (lf 127558113624159) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 981874338628845584) (lf 1062964973397491772) (lf 13892706443)) (node (lf 32439284441139) (lf 8264979100320919928860) (lf 32439284441139) (lf 32439284441139)) (node (lf 7584096329) (lf 1098983321566609416) (lf 7584096329) (lf 7584096329)) (node (lf 16712130743) (lf 1098953083654438920) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 1116988376039227438) (lf 14429905047) (lf 14429905047)) (node (lf 9002857884217955877012) (lf 1135020364117164072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305051) (lf 1004400584444756004) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527069) (lf 1098993767195508818) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319055) (lf 963883583041880142) (lf 1319055) (lf 1319055)) (node (lf 68723839311931) (lf 8855337975369133785142) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 101161445818424) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 8560090981101837107236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 8560136024794692288562) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 8855301925681393827856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5973286921) (lf 8855446074954330406990) (lf 5973286921) (lf 5973286921)) (node (lf 1990771) (lf 1044912088491556872) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 819744752848519196) (lf 129756466593874) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 8043708243428550230044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482323) (lf 108864470089798) (lf 16443482323) (lf 16443482323)) (node (lf 113643749955258445145505848) (lf 828752500785348644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378251) (lf 878304194132918326) (lf 1946378251) (lf 1946378251)) (node (lf 9076653869361651925158) (lf 7379562416274619760686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 120957285687332) (lf 1827035) (lf 1827035)) (node (lf 1007679) (lf 6272640663966070390804) (lf 1007679) (lf 1007679))) (node (node (lf 4362346513) (lf 1080983770423492698) (lf 4362346513) (lf 4362346513)) (node (lf 12953559221) (lf 8043645209526441345082) (lf 12953559221) (lf 12953559221)) (node (lf 66528037642281) (lf 122608163684412) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 1062952877158793252) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907717) (lf 3473785) (lf 7748479288848530505784) (lf 9731907717)) (node (lf 1351821) (lf 8043744265628499492880) (lf 1351821) (lf 1351821)) (node (lf 1053962173398212802) (lf 9150666047623862812768) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 1062939681140015112) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 1116999920441557020) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864357) (lf 864790088797028392) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 15838838879) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615723) (lf 1044926382411153446) (lf 8389615723) (lf 8389615723))) (node (node (lf 1279039888305635348) (lf 900822190994817082) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416639157) (lf 7896044232040197341236) (lf 12416639157) (lf 12416639157)) (node (lf 1892581) (lf 122606687289382) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 9002839851673342902292) (lf 1958111) (lf 1958111))) (node (node (lf 417827) (lf 702640709391581200) (lf 417827) (lf 417827)) (node (lf 1564855) (lf 9298167921729048674362) (lf 1564855) (lf 1564855)) (node (lf 1117020816129425608) (lf 122609641013330) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359023) (lf 9003056033251550101540) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 909830489962414118) (lf 1204363)) (node (lf 56628540153895) (lf 1134986279256391696) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027664488512367419398) (lf 9150593972437638709312) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16980484325) (lf 1098993770618060882) (lf 16980484325) (lf 16980484325))) (node (node (lf 702640716170477700) (lf 810737552788455440) (lf 9003056044246666379320) (lf 702640716170477700)) (node (lf 16040452239) (lf 7084360458003596869660) (lf 16040452239) (lf 16040452239)) (node (lf 6510207049) (lf 860290892048072712) (lf 6510207049) (lf 6510207049)) (node (lf 16980549861) (lf 9002839845076273135624) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 819750800632234030) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 1080969471201902632) (lf 103916265447573) (lf 103916265447573)) (node (lf 138003542139091) (lf 105013293285396) (lf 138003542139091) (lf 138003542139091)) (node (lf 1711436586065756220) (lf 111063292018748) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 8117414155484147122316) (lf 927851485340483656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 102816351084699) (lf 9150566944242804670516) (lf 102816351084699) (lf 102816351084699)) (node (lf 958565) (lf 120959098306610) (lf 958565) (lf 958565)) (node (lf 17249018049) (lf 8560036937906308562980) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 1062952877561446442) (lf 11074117765)) (node (lf 57727112241161) (lf 7600878292670588829712) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466157489704943750) (lf 9150593976835685220424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 1099005865245966440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 1080953530431176720) (lf 1044956072446328892) (lf 7600842263877932630150)) (node (lf 92487031319405306755432466) (lf 7379562406379015110684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 122605479755796) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 1099008060578234376) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805747849) (lf 837768497676632116) (lf 10805747849) (lf 10805747849)) (node (lf 30239992635415) (lf 1008926169741606952) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 1004406082002976804) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 15839494284) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269903) (lf 1080977173353726030) (lf 1269903) (lf 1269903)) (node (lf 35738221977629) (lf 8043744286519220420662) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257863) (lf 1044936275599810616) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 909828290804908068) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 9002902918560800620594) (lf 13356032135)) (node (lf 12550758539) (lf 7896107262643771342864) (lf 12550758539) (lf 12550758539)) (node (lf 7047028745) (lf 9298239990318203011150) (lf 7047028745) (lf 7047028745)) (node (lf 7852679219) (lf 6567707497755597504520) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 134153975529560) (lf 10134659219)) (node (lf 31339638579221) (lf 8043744272225569259548) (lf 31339638579221) (lf 31339638579221)) (node (lf 16376365266) (lf 115458116935762) (lf 16376365266) (lf 16376365266)) (node (lf 141303956283625) (lf 945846091097194532) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361555) (lf 927841589735833654) (lf 10537361555) (lf 10537361555)) (node (lf 1515577) (lf 8265042160611307880494) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450662432) (lf 129753378447396) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 8560054943508725055508) (lf 2105595) (lf 2105595))) (node (node (lf 10805813393) (lf 1080987066810892384) (lf 10805813393) (lf 10805813393)) (node (lf 16980123837) (lf 9298023806540972556346) (lf 16980123837) (lf 16980123837)) (node (lf 108807456308923179341512744) (lf 1099000917242314812) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 891802892078989348) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3375485) (lf 1062952878500970552) (lf 1138699)) (node (lf 1941645) (lf 8855419019271705673744) (lf 1941645) (lf 1941645)) (node (lf 8634058124478159274122) (lf 105014367084580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681444) (lf 6789149491433807593480) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182836931262867980292) (lf 98966985670696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524299797) (lf 1008905279020367912) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951382) (lf 134155385012340) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 846770197829746730) (lf 8255135803) (lf 8255135803))) (node (node (lf 1279055281669775380) (lf 1008908582051905594) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 16711622839) (lf 7600923348458071916596) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 129753512927270) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 9002857866071852417044) (lf 8658067577) (lf 8658067577))) (node (node (lf 1466531) (lf 7084252365015470014480) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705601592) (lf 7896107289032050409536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960491) (lf 14967079114) (lf 7449960491) (lf 7449960491)) (node (lf 3424565) (lf 909820594357616678) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155659) (lf 3359035) (lf 801731999043043366) (lf 155659)) (node (lf 10773348927599102173218) (lf 8855139796094808195088) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 141300197728441) (lf 9298059838636526469184) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 15839518922) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3506557) (lf 111063023157304) (lf 11476787339)) (node (lf 1433647) (lf 9298239956233342550032) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 105012756807688) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114419) (lf 1062940780651659272) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312403) (lf 109964249595944) (lf 10537312403) (lf 10537312403)) (node (lf 93091568025198314593222676) (lf 963870381587218472) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526426882121) (lf 860280997248581652) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 129754318602290) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 1135009371618508858) (lf 88521223348365) (lf 88521223348365)) (node (lf 1116998273120780468) (lf 9298023803242437673012) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 1044940128319766570) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 129752304910356) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3342661) (lf 9002857875967457067046) (lf 1089541)) (node (lf 127005338427527) (lf 8855220860888101011472) (lf 127005338427527) (lf 127005338427527)) (node (lf 113812943986823) (lf 8265069196502723313736) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 127550328922200) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 878307490117713936) (lf 8560181066288524214332) (lf 5301723143)) (node (lf 1974447) (lf 9150395794262824747036) (lf 1974447) (lf 1974447)) (node (lf 7583948817) (lf 945860934235734024) (lf 7583948817) (lf 7583948817)) (node (lf 2023543) (lf 9002857859474782650376) (lf 2023543) (lf 2023543))) (node (node (lf 1237127) (lf 927848737299611694) (lf 1237127) (lf 1237127)) (node (lf 134702859460773) (lf 981894675969933352) (lf 134702859460773) (lf 134702859460773)) (node (lf 138003407855819) (lf 129755191083028) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 1098981672567603260) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 981894683016511560) (lf 221207) (lf 221207)) (node (lf 9224227824150620029098) (lf 9298239976024551850036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241445) (lf 1099000916571226162) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 8560054952304818077732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 7748461271151486107698) (lf 4764803079)) (node (lf 10920724715757726105608) (lf 7379535378184181071888) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 4899528713) (lf 8043744299713359953998) (lf 4899528713) (lf 4899528713)) (node (lf 132507192107241) (lf 738667313829806088) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520417976457) (lf 1135014318145765392) (lf 1099008064067895356) (lf 88520417976457)) (node (lf 133603213615283) (lf 9298023790048298139676) (lf 133603213615283) (lf 133603213615283)) (node (lf 14698602707) (lf 122606687715366) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077785) (lf 891794099475628052) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 87970997764232) (lf 981891933230809140) (lf 87970997764232) (lf 87970997764232)) (node (lf 101717107957911) (lf 1135030259721961512) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 122609103831076) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872510601273245884) (lf 6789140490831622602772) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826967) (lf 1008923977362178134) (lf 1826967) (lf 1826967)) (node (lf 12953559227) (lf 8855446061760190873654) (lf 12953559227) (lf 12953559227)) (node (lf 16577781927) (lf 1099000916973879352) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 9002839860469435924516) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205138888510980100) (lf 3309941) (lf 129754318176306) (lf 9740205138888510980100)) (node (lf 1400997) (lf 9298059812248247402512) (lf 1400997) (lf 1400997)) (node (lf 127556839325832) (lf 9150593984532266614870) (lf 127556839325832) (lf 127556839325832)) (node (lf 16443662515) (lf 6272631650169745866760) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 134156257230936) (lf 14161207443)) (node (lf 29140480991253) (lf 8855446047466539712540) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 14765514892) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 1098968478428069924) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111123) (lf 1008913531129298998) (lf 14698111123) (lf 14698111123)) (node (lf 66524816023607) (lf 8855446057362144362542) (lf 66524816023607) (lf 66524816023607)) (node (lf 140752589668512) (lf 1099000915631702052) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056439) (lf 7748434233061047418900) (lf 2056439) (lf 2056439))) (node (node (lf 1843361) (lf 1135030264486920288) (lf 1843361) (lf 1843361)) (node (lf 9298023808194401697948) (lf 8265069188806141919290) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136905372803301) (lf 122610312069190) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 129755929411620) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 6936804525309719674918) (lf 1204357)) (node (lf 12148056197) (lf 837748699420753936) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545760) (lf 9150512907644345892928) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772246187) (lf 122609640079442) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3408255) (lf 1044936275599753272) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 864776894657396764) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 738665112055087112) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662517) (lf 8560090965708674318344) (lf 16443662517) (lf 16443662517))) (node (node (lf 1286293) (lf 123158389325864) (lf 1286293) (lf 1286293)) (node (lf 134702591025331) (lf 864793387331960872) (lf 134702591025331) (lf 134702591025331)) (node (lf 1549304248486510664) (lf 860290892853379092) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16846119099) (lf 945857086213472312) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 927848738507571264) (lf 121506572181645) (lf 121506572181645)) (node (lf 67623924949035) (lf 8855337974269622157364) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990819) (lf 891817741525762098) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 1099008061383540756) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 1044956070969933862) (lf 2483200005)) (node (lf 1035927981061849222) (lf 7896017190651223769104) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023109831) (lf 8265105225299742343240) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 15839518808) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 927848735286345744) (lf 120959836586044) (lf 11745239183)) (node (lf 16174817425) (lf 7084387479601361141788) (lf 16174817425) (lf 16174817425)) (node (lf 925793) (lf 1044940126038065160) (lf 925793) (lf 925793)) (node (lf 16712130803) (lf 129755929182216) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 1135017065582231592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675162) (lf 1099000914557960212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 14765605004) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572614215221262) (lf 1080973874818842696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1548349) (lf 8265006136212335362102) (lf 1548349) (lf 1548349)) (node (lf 1099008067021611172) (lf 945860937456959544) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3285391) (lf 7748434241857140441124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 9002839868166017318962) (lf 10134560903)) (node (lf 32438747488267) (lf 7379562399781945344016) (lf 32438747488267) (lf 32438747488267)) (node (lf 860233) (lf 8265123242996786741326) (lf 860233) (lf 860233)) (node (lf 17248952557) (lf 846753704886894600) (lf 17248952557) (lf 17248952557))) (node (node (lf 720655664502898824) (lf 878297595318222876) (lf 1044943972181147718) (lf 720655664502898824)) (node (lf 8929061901273753084066) (lf 9150485866255372320796) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698569875) (lf 122607895674936) (lf 14698569875) (lf 14698569875)) (node (lf 66527500640313) (lf 1098959682335047700) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101165808386184) (lf 1135006073083625524) (lf 101165808386184) (lf 101165808386184)) (node (lf 100617327796375) (lf 6862999539014284247086) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 105014367027236) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 8560027921910960783380) (lf 1007735) (lf 1007735))) (node (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 103916399665309) (lf 9298276005921082507318) (lf 103916399665309) (lf 103916399665309)) (node (lf 62129454243881) (lf 945859282216828988) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391773) (lf 846766895805202468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9731907719) (lf 3408249) (lf 1099008063396806706) (lf 9731907719)) (node (lf 15906201765) (lf 8855364976076177129488) (lf 15906201765) (lf 15906201765)) (node (lf 120410416439435) (lf 9150593986731289870426) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 738665111585325064) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 9298275991627431346204) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 127552744915039) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410180968632) (lf 111061815623718) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8043618171440365453450) (lf 1135007172595253302) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279119913) (lf 9297978767246163886132) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 1004411579695415334) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 9002812830075578630164) (lf 2023663) (lf 2023663))) (node (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 516143) (lf 8265105217603160948794) (lf 516143) (lf 516143)) (node (lf 9150666052579048063176) (lf 129755660410950) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244331) (lf 1044956070835716132) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 8560118003799113007142) (lf 1204359)) (node (lf 30239724216359) (lf 1008885487810969616) (lf 30239724216359) (lf 30239724216359)) (node (lf 178127595175940) (lf 9150548936441364922432) (lf 178127595175940) (lf 178127595175940)) (node (lf 16980484331) (lf 129756466503762) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940485) (lf 89619861667856) (lf 129757137535032) (lf 9731940485)) (node (lf 16040452267) (lf 1134992876326158364) (lf 16040452267) (lf 16040452267)) (node (lf 794703) (lf 860285394489851912) (lf 794703) (lf 794703)) (node (lf 16712114405) (lf 828737104132898824) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 138549404860456) (lf 10537312389) (lf 10537312389)) (node (lf 134702322573477) (lf 1135009369000722472) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696389844703002650) (lf 111063493410836) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227619388) (lf 129754721255480) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8117288054694580748428) (lf 1080969474624847936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138001394393267) (lf 8265105214304626065460) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852597349) (lf 1004418177570586674) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 6936723459416915230756) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 8560090984400371990570) (lf 10000343173)) (node (lf 57727112241189) (lf 9150395787665754980368) (lf 57727112241189) (lf 57727112241189)) (node (lf 7896134315035445444742) (lf 9150566955237920948296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 15839494239) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 981891930814890000) (lf 120958896242748) (lf 11745222791)) (node (lf 32439284424723) (lf 8855274910680699322396) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510157841) (lf 1099000913752653832) (lf 6510157841) (lf 6510157841)) (node (lf 16577880279) (lf 1044956068956667912) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659209) (lf 1116999921649516590) (lf 10134659209) (lf 10134659209)) (node (lf 9002857885867424645268) (lf 1008923970718318632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 139103322218715) (lf 860288694903832612) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 14765097048) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564833) (lf 1008919577168183374) (lf 1564833) (lf 1564833)) (node (lf 33539064504349) (lf 9150485880549023481910) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 122607895248952) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 1062947379600572452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3260777) (lf 1062952878098317362) (lf 13355835527)) (node (lf 12550791339) (lf 9150449830861283524624) (lf 12550791339) (lf 12550791339)) (node (lf 7047028745) (lf 9150593980134220103758) (lf 7047028745) (lf 7047028745)) (node (lf 7986913395) (lf 129751768432648) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 1098993771356258386) (lf 5570207763)) (node (lf 1482805) (lf 8265069172313467502620) (lf 1482805) (lf 1482805)) (node (lf 14832787605) (lf 122608835199046) (lf 14832787605) (lf 14832787605)) (node (lf 136905775554793) (lf 846766899294863396) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 864791194952532022) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651925142) (lf 8265006131814288850990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 122610311790628) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 6567788569145960087572) (lf 974943) (lf 974943))) (node (node (lf 6509830161) (lf 1117012567442522202) (lf 6509830161) (lf 6509830161)) (node (lf 106115557138589) (lf 8265006138411358617658) (lf 106115557138589) (lf 106115557138589)) (node (lf 62129453998121) (lf 120958896300092) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 9002857874867945439268) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13490004101) (lf 3539321) (lf 846777890921480248) (lf 13490004101)) (node (lf 1941669) (lf 8265105194513416765456) (lf 1941669) (lf 1941669)) (node (lf 981897982089117834) (lf 9298240000213807661152) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867109) (lf 9002749773083725561864) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1243008891726479364) (lf 1134996726765027356) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 64325255864341) (lf 900818886352863272) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 15839518860) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 129753513295910) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478020867438799962132) (lf 900827140340645946) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 136901614297269) (lf 8264979113515059462196) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 122610311807014) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 846758099712180244) (lf 1958079) (lf 1958079))) (node (node (lf 1351843) (lf 6641530507245635469328) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 9298239979323086733370) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465800) (lf 13557555288) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506479) (lf 1099008062457282596) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 846767995316830246) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 7084333429808762830864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736546106405347334) (lf 9298167925027583557696) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1135039063399416036) (lf 1099000918718709842) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 878300893047848976) (lf 1099008063799459896) (lf 1171471)) (node (lf 96218744414351) (lf 7379508363183486566428) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583948873) (lf 1004406080123928584) (lf 7583948873) (lf 7583948873)) (node (lf 139104664461493) (lf 846751502642413576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691175955) (lf 837765199141748782) (lf 3691175955) (lf 3691175955)) (node (lf 134702859493557) (lf 1116998268757737512) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510733439131) (lf 122605479329812) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711438235534524476) (lf 945859285236727868) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 8117414157133615890572) (lf 927851487487967304) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138001260109995) (lf 8855446060660679245876) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 120958225211442) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 1062940782530707492) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 1062977066817617962) (lf 11074183301)) (node (lf 31338833158153) (lf 8264961079325340647440) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 9298167929425630068808) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 134156257845364) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 1080971122617221136) (lf 129757137567804) (lf 1187857)) (node (lf 102816619602099) (lf 7600923335263932383260) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618214931) (lf 105014367453220) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 738671712144752660) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458901) (lf 878304193998700596) (lf 12416458901) (lf 12416458901)) (node (lf 65424633258023) (lf 1080983764853276712) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980386013) (lf 891817740586237988) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 129757942481000) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564827) (lf 1117005970372755534) (lf 1564827) (lf 1564827)) (node (lf 68723839311925) (lf 8265105215404137693238) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257831) (lf 129755191377976) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 828752497295687716) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 1044946176170590258) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 8043681215233716191248) (lf 15772115115) (lf 15772115115)) (node (lf 128106595147913) (lf 8265123247394833252438) (lf 128106595147913) (lf 128106595147913)) (node (lf 7718199347) (lf 8559955857719852957704) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 900809546141335580) (lf 129757942988904) (lf 10403094675)) (node (lf 64325255864371) (lf 8265105201110486532124) (lf 64325255864371) (lf 64325255864371)) (node (lf 14765670548) (lf 122609640505426) (lf 14765670548) (lf 14765670548)) (node (lf 141303956283577) (lf 90169349439524) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 963877534855512118) (lf 10537361547) (lf 10537361547)) (node (lf 35737953558581) (lf 9150485876150976970798) (lf 35737953558581) (lf 35737953558581)) (node (lf 140752589668572) (lf 129755191214116) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105591) (lf 1062942980480253972) (lf 2105591) (lf 2105591))) (node (node (lf 12953329821) (lf 1080987068958376032) (lf 12953329821) (lf 12953329821)) (node (lf 139101174472861) (lf 8265042167208377647162) (lf 139101174472861) (lf 139101174472861)) (node (lf 108807751456828358694338600) (lf 122609104109638) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 8560181053094384680996) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9002857885863061717048) (lf 9597722763)) (node (lf 15906349221) (lf 8855446040869469945872) (lf 15906349221) (lf 15906349221)) (node (lf 1695823) (lf 122607492390962) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316468) (lf 6936723444023752441864) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1243022086335799300) (lf 100066497314856) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 64324987297813) (lf 1080962874132037672) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 860277698713649172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 129753781731370) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 1008913531397734458) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 7896071253637961613364) (lf 12953526453) (lf 12953526453)) (node (lf 1925351) (lf 129757338714150) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 909835986312675348) (lf 8658067569) (lf 8658067569))) (node (node (lf 1351717) (lf 7379400270195359711248) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 8043681241621995257920) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266859) (lf 127556906377320) (lf 8255266859) (lf 8255266859)) (node (lf 3359031) (lf 8560054953404329705510) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p37708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x155c27e435387ea0d4a1abc3f506ad0b560fe82d4859f07f416742d383fa0b4a132c1fb04c910f6208843c8873104421c4435882210d221bc411086d11e6209847888f7104c23d44f98aae13e227dc55709f5103e1f8840e8a671554299452f8aaa14ba296c5550a5914c62aa8530a1ff104c87f45618aa615822afc5530abd15962a98564a423104490c51e386fa48422c8c59123c5460e2d69182a247155c891419f83fa067a896c3f5225944660fc9118a47f1694352523da20e08bc2df8466a47704a491cc10f028d08b62e4822c8fb31f640d752378062105a91ac0d723ed48ce2d285f12463160435247e990e61fa2917c12b23d6051a41bc84b106d200e4398802a45b095c1d2522b82c20652914c2290456002c2ba8212a44f19fc20b8867904a219a912c0d523ed488e3e38866a443015490a9166a43f171c2df86e6a43b079c0a6521b80a20174233521980ba172421e521783fa1c1437f82d4a42b02dc0598024a427160c00d9166a4230fd435a812906ad483e2a5878f0ab9158e29f8562a1fb05a487e520d825647b2905c1d10766055c0bb520982d602ac0e552078b4617d23eac81d0fa948160f18144a4071c141d352018b7e17d28ffc62d0c56164a8fec3f502520d4a438c87310e147ee2df85f0a3f31d7c3b3873ca3ef00c407d91f5a332105a8f9c41509c547c60af8095032947be3c9861b0e7d47b62ab86bb085213fa8f5c557220e475c35d84fea3d3079c0a451e78f26452c8ea8592a3cb104c3078592a3c7160c00d822ea3c3154c0f387950ac50ea61f983a8a3bf06c40dd81448fe7203c3f951dd83b606ec0cc51dba3aa475a8ecc2d5004a098c0b483aaa3af014411751d58b8e170c3bc51d384ae0e9a15dc1f5057547460ed8144a39f1c141d4514b8f26452a8e6c797081d1ee642287b8a397078c0a651c982520d628e3c1f90b7e08aa8e2c3f103ca0f6420751c381420a421d5c3f3075547061f98705075546fe3be86790e3146f62cc85dea37718e431a8592a37313a428745678f3e159a8dbc457088e433a8dac4572367166420b51b18ece1d7437651af8efe1c628d6c12b09f946ae0d881bb028d46a61f986630cce0e9a8d3c66509bd20964228824a34b06c40dd814ca34716b435251a181ae00bc17f9125233f448407d47c7908a1f1a8cec6510c961de28cdc1fd024e0394117858105a1466641387c9901e1f228cbc57f0b021c42883c5c9220d123e2a980b1091d46561f887a303d6103a8c9c7970e8546463c183fe8e8f026404a874700aa00928c1c1f70656460a8c7c7f90f8546368b487910ef1462e20885590aae10f28c0c7a32301462636d86e30ef1461e1508089017611e23fcc8790ff146160fb8321230700fc10951818aa607ac2b3517f83c6053e05880ce8297052c0d9814ea2fb03b4269434187da0d028bdc7b71041454e1f49152a2f3104402b80bb087908b60fc805d053608b28bbc345220d45d60428476a2e7058c0af8476a2e320443fac88d0fe945be0db81c9019d1f3e44087cea2db07948b5c12b029945a638086ff0b25459e0fc822ca2cb021423c510783f2441a8b1c60b08f211d400f87070b2545861f8827b081d457e2d286e10be14576381853d0e85456e0ac8518a2b3189c10b8290a21f156405d910ea2af021423d51558c16164a424c819109621228a9c1d90805454609481e506f205328a7c6fd02b60e428a6c3f30e1a452e3158778a293154c2a08562a28f15541f9870f0ef145162f286e4a2871a4c3a0419f8ce203b4168419d833a06c40cf514185d6035407e513f8b36082a89ec5b70096108289dc7df0f6f21ec3db47b38fc61ecc4128416a273207c20b46ef8e0a1de2375c6ef0ebe1baa89bc243041144d6848827d1e21081e0f78206a267113c20b513183de0bec106512f83b60522896c6bf026a0d5a895c44f211d44a609e81370395449e337870f05a544962cf82ff0419448e35f813509f944863f087c590ba1f1288fc6d70dba1de288ec7030a5d446e2a98566a227104c88951198b7e0d2c02c822ea22f04fc88ac1390395444e307808f08f1444638683a690a7037c06e81ca8fcf214c3f3510f8c76123a876c5590c76124a3a3c17f030e02540e580dd21d91d163a2875d0e8d43b60fc809d004a05fc0c390eca20707f418c9102905f15642474829908a20ba3d4c7a91051214e43c885290ab09f47f347ed90f21fb241ac12b03951ebe3d788348f571eac42a482b8f5620aa886c27304ee3c92435c8790fcd1fbe43587ee8f7f21843df4133825e04cc012510b826204b40125109824e0494012510780ba08ba200c3e908014416043829504c92ec618680e105a12c2e5d8836d06be0dac5854bb1a20a2ec41b08b1ea20b0d8c1b78b02a207038433382d0a20306cc0dd819aa1ff057c0b1847aa1f306d40de819aa133426417d8fc0a1ef111422b84531d5108260f78208a1eb43dc87c90f49e073c0c76b82e91e4d43e687c8fd705b6416287ec7650eba09741d550f7a1ee0bc416c82ed1f7143ee3b2875d02c20ea287cc2df05ea3eaa87ad0f521ef43dc17282fb1f5143de7e382e1209d43d67dd904305d241fa879cc3b0962298a878c4a9095a125453650ef895612bc24c8c26a1db01640e54e45a1da39140158ebe9c8b3914876c029005e391a875c1d907fd) (ReplayFast.packedGroup 6 0x2a042578a848bf312c42598c748bef17dc2ba85f8a61f095c1d5530d82421ab40d7880506814c2e082811300494c2626384fca60f16a43524221808a0882982c6f70e3520364068176a60705740838196a6030ad48a752ff856a0e4297ec0e105994bee09a84fea47b04ac27f455d8aba48f438c52f9898e1d9c29752f7882a104c29652f582c20662979c6ad06814bc60b381caa5db1f4c0bb52eb8eba1d84971c531257306f44175275a51605e2406c7d31019493609591a0974b0fac40387b10722047415983569743131c8914b9d8f56208251bcb9d146d01c60388024954f1db43a14a37974a49345539275146e07742578561174149d69268aa7097649d45d0524da5c64ae492652e3954e2e94257854117414ae62588ba10a822a9a938c70d04be0eaa92bc3f325712ea601b922100492a9e9758aa7175249c45d04ba9a4ae4baa553cba9154e12bc9764aa7954e2ea65d28b9d855a4baa5c2c1e90acd2a9e55392e3170a07445d48783078212bc5d092a70dee2e72977c0f10cea12f427152ed8a7e2e82975ca3709622e84259927917494ba63cf855e973b14d45ce52e7901e056437b81af09da145a972cea5204a08d47ea52e3855228dc25982ab17494b868838468a5bf04a40a452538f2a494a968c25d25a14b762138490a29307843cf9148a57705840ed92baa5b7100496cc17925af1f4c40c527d8f2a49f296ac03f04254b4e11192d185920092967c66b0d814b362d385f4a557055c95552cb82ba057c01252ab87764aaa964c1cb069e0a82963c7a30ac94b160ed810f23560652961c15d020e0662960c75f0ece1d0a95fc26505094af635b8778a577043c0ca52b98e120ea495bc66b0ef14ad63d587dea56743fc24952b18e1a0eaa957c1eb0ac71e542b1527f878249fa423c3bb108d4ab63b782a0a5571be41c948358aae20d2954c783254f1004952c71b25472174409520982164822950c10f02954a7e26391aca53b1f94413529b8386051294cc25b0c214a5e8858358a52b1c3c29952938c32164a948c4c70a65211e0ab81d3108e1f3c0bc528f82520d5a946c03b013949b63bf81590dee1c6c9368518a5171f54444415b82b61462944c1b5250f070c0a3528580a2459a941c6310ca54a062df9166a4ff1e0c200527d83c2150c2b2527b83ce158a93cc79f247549de2e4843aa4eb07842b05273837a033a938c1e90ac149be0f085410ac149b64078886a4d701e48bf526983b6043c0cb526782da1c3c298526583a2498e3c68400a4c307a488d525f8f1e100292ec0390425496e0a58129070d49662d285f4a4af0ab42578ba490c7206c4315255807248b2929c1e90ac549460f08564a49f488403d524d855a28da925c629052149262df91d6a48f1ebc4115245878e0b4a921c6f70a2d49060e1814ca47b2174423523b83ce446a91cc8250f9548be01f922d8b4e084a910c04d009e072a904c107004947ae2de91e78b4617c28edc1af109d47663178490a3a7167491351c983b648e28e1c1db247546d63178652a343108c27f519b8dee21ca8c8c7810ab9461e076867105a5458e0fc91e6a2b707f48ec474780761d1a8a5c1f9247945160fc922ea2870fd48e4514183f2476a89fc413230d44c60fc9220a24b07e48f550eb805203ea449c3f32459158e2a9856291231554904488f805a46d2446c7012295222e1f791c291030fdc8e9487f8252466a43dc3e9232121e60f791a090e715348ad4865805e4492430c59f2261212e0f7913e908b104c8b1484180624502201c6b122890fb63c89142840b07bc102434387d2100a147c3ef051d094e0f9825284ab07cc12a425183e6094215ec3ed068508860f88220843f07c410f429187de0a42146c3ef0519082e0f7820a841b07bc10641f583ea0af240ec3e921d50ffe1f483fe87fb0fa41fe43fb87d20fea28ac54d0a2914662a685189037207440d41af909606ba3e9c84b0fa5203e42588408f83212c3e047e5901e1f923ddc80f0f750026422800890bf218442f47eb90c21faa3fec8730ff92176440887e907f220441f4809910220223edc88d0fb51ec644687b0907b223441e4807911a201a3ffc88d0ffd048e42e812290a32174432483b90ba20ea41cc87b10711e9e43c87a6906321e4418475b911e1d6a427c8930eb52136448875a8fb7222c3ad4573909a15ca3ebc8510ae51f2e4278572835f1f6c0d747b18fae06ba091c7cb024500263d880088f5b1eb400447a78f4e00221c8c3eb07210e4e1f583928a2f153428b44f18a9e13c22aec54b0ab9483e0ec920ea4070fcc901511d8aaa44722b3c5530acd47361f891cca3af07e48eb51ad8aae46b28f2c1fb23c9473e1f991cea38b0dfc8e251778b9245da8a9c78f22a545ce2099172a2eb104c8ba517d8ce245f28abc41322ad48660f09148a24f07f4893514f87d6453a8b2c41322c944461f9911085430fdc150421383ee084a249c559092514ae2aa852a88fb104c23e4477882611da23ac41308e92ec60fe8bb0891b1564246448b8ab2122a248c55909210d561fa835486b30fd41ac435b87ea0d6a1d6c3f307590e9e1f983a6874b0fcc1d2422f83f208ba115c1f9045508c60fc8230a20b07ec88242cd83fa0b32168c1fd05a1134e20a84d2845307e4114443b882210ea280c5570a0113fe2ab84fe89fb)) (q (ReplayFast.packedGroup 6 0xfcc2bf83f704ca16c49128d071a1e34b41c5865d0ff6036c68c8d1708f6146c69047fb83ea1fec414841f08fe11e468b4d83a6ba0fdc1fa822b0aea4ebc6b281c5036e36248c281469acb4d740fc83f507ee48a41ae81c5036e04540a24ca1888a115c6504d4984ee38e2223c5990b3a38f471c8d3f088e09bc6c34d3f83f20fd41fb83232451111e2cc8e390b3a38f49cd8de926ba32bc2238dbb1a9237c46d18d3f04fe37626a4c1c5036e0cac0a24d3f85b24db22cfc59f1a4b16642d08d588b3f33148758d490b3e34949ae939b1bd232bc223804700660fd41fb8229045600542bf85b1041a1f743d4841f1bfe11fc23c4d338afe187a692ccc5275633142cf90eb1a9233fe019938a99ab0fcc1fa8c8d81c20b522cfc59f21d635246468d58992b18148b24c8da73634fc22293af1a66045464a459fa1d635242cf8cd5038a06dc9ae8c8d028d33566ac8d6526ca28dc3638d4e992b489467f459fa1d635249cd8c950b3e37a4019935d1a4a32822cfc3f507ee0fc466a8e3d1b0608a49ae8387008632bc6dd84470b3d360e3b2877327721b9a66ac7650ee6335437283f507e20e1a66ac0330eca1dcc3738a3726ba349465a86c91935325666a8c949a4b090c10587e3104a223a66ac0f126ba4d9a64ad0eb1a924e6c64a806119aa111c9db8d25038a1dcc27f84671c4a2e2c27484d91c21335603086751b1e35249cd8de908ae33546c1939b26da09ec6e4536d87e60e2c2338b7299ab09c466a4c95a7364db464a93a8a6db4d746574c958cea363c9cd83f307ea0fdc22293b326da08a4115935d002a15fc1328467192a0e2c5b94d538b0e1a926a4c2d71be24e846998d531a6e4ee49d082d71be234cc6468cff05c609ec69d4c8d9a9e4e6c69f935d191a011c0168d59088a16cc9d2881f09b21ea46a484e90841354e16b83f307e20b7c16e82d91aca33fc69d873707ce06446a953a185ae4eec6c782e105ce4db413d93a0a74b4e6c20b8455236d4e86019939b1bb23724222841727424d7464e536da6ba4db471e824319694db61f983f1274a3764692873726d94e96121827b1939363e6f8939b1b1e368c9d2824326ba325a9d2c03327494eee16b8df10cea0ba417a8d8927730fd41f89368a76f00cc22282432742105a9dac03327614ebe1f983f507ee4ebc11453b3806611149d8c7b304154ebe00b82d50b0208aa9d6c04700d537c61f983f507ee0b3c1668581002e08c26c7c3f307ea363c9bd8df0a7574e6c2228457275143ae71c90eb26ba32c29d2c44527494ea69ae8ca0a1d743ac1218d5ea1d74e6c8758d3f08ae4e9e01993a58f660822875d0eb1abd4e8e0159310a74300ac94e539f87e60fdc9cec60f011e0992875c03308ae43aa911c8270f7601aa875c047262135ee06a82eb1af6488c8754d7b8b2e0bac6bd47af8f5e20b2988c06b0f6f1edc3ef82089af719746bd50f1a62243c4613849b14c14e6e1fa83f72733172402e8230a72f4e5c9cc8e310d9238929ccc6cf0d9638f29cbcdb31b761b1c6e2539587ea0fdc8e353938bda1b929c8c60522ad4e3e00a809ca71b4b5c0bb538b8f6608329c4c5b308354e1e28d9156a70b014c21d4d7b8d8e19fa662ccc504fa35ea9c1c3f307ea4e06076867105a94dfe302861ea6fb09e419b537b8cce0b3a5bcc3b316f12aa622a841695372a7454d83b515514de6017937781f6448410553758eca1dcc37651bd888a16cc8de537380664c6a9b8c5bd08754dbe32f80db09854db608783e6a6d7003c1095369a6ca0e1a3e2c0fb0f8a1f84106486990d21f941065367838a06dc0a353658eca1dcc372536380724d862d68212a6bf04540a4535d87ea0fdc9adc05104514d661df887a87d70fac37c87daa6af4d5c5bd83b516e54d5e1dc83bf17a104861da81210d5a0ad41af834110f61ffc4085355a6aa4d5c61384a714c14d5e25d84a314b54d565318c29094a30ea9a6ca9f17220eec5b9529da53a082295bc66f256d4d2e37c871a840b00bc1025349839e05e25eac68b0d3a46ea439c67526962abc9a68bdb26922f5c29f853517ba2f543be86f70e2a221c4078872a6a71d8488d5351837614ca9a7c12b028d4d36349869b17ba0f0c5b8534b8a822f5c9a4d349096229129a4c4af055a2f622cfc02b047e167c17a934780d644ec105534582da1c3c29753438f221a4c374455d8f0215729a0c79b0dd14cfe05580ad004949462a0879b24a14cf603a806f00494cee0ab86f907214ce61e991c0a58f07ac96353378d7a0d6a216c42d0bca118299ac79b22350af6356812105794c6e2d0841698574c6c25a84a318554cce35582bca6634cc484d86cb21d14cc636386cf213d4cbe35486d2a65b05740ca40e781d6039c0e5532b899e151a994c4c709f14c9e08c8194a64b4a3c094831102914c8e0b083cf032929c69918a81092e29c2991c4b10936315a990c3f302c2072a96ec0b90c5e4b7298fc16107554c7698e931f1882129c615531f894212e462d531d950a29c424f8a64a637310424e8c5aa6334c6463a8a85094a316a98cd3190976129c62b53199502128c53848678c7602ec248467d90ce19f2979c12125e54c5e25d8c3ca62b0b5c97e90f4a4bf076492f5313a6262a0462b84a118794c4e9898a71093a2992989c4b7094a30aa988c497096212a452d45f98bf2) (q (ReplayFast.packedGroup 6 0xc8c1858cbd19fa332c01886818cba035420b881f104e208c3fc87c90d0144e620a917ca26716ac92e4cd7848209dc6614cc799ae484466350eb806609fc6614e3d8aaa156471cc60508e938c62ab8559087e115c2228c8919ae389602984369c3b16642ab8559237a335c9088cc70b6a177c21f8457086e014c6444e178f021c7a708c70f02da0eaa704c7830dee4a9a6ffc3b105d6453a6f8c05d24ed37a63cc86ec8ddf1e4c3774dc981aa197417580fb231e07d26e2c4530b321b3c11d85de9b4b06c49394d9d8b7e336a6cac29322cd363e6c782e905d639626c7ce5d05fe39a26afc5bd0871349e3cc86e51a3b1dbc3294d198e0614aa68bc581045d3426307847a9a0f4ad41044ce782c614ca66dc345045d32e6382873e844316d41104cb5868a0b4234fc69f0e7d329e00a847896df10d421e805308d52da612e816907491f7606d82e103ea1f7410647e1888e0fd41f88237046a0e1c0a086e1195d0cee664833b05c233443f08ce686771684019844709b2336c32f80db16d2333419d82331abd2da667085a1006608343f18825082e1154430c141190d1f8619483f307e2064468b46838ff6019465c86830fc2218417082e71a1d2d3e226844f1c49218601985a1041a1f8c41284170f8e1f84430844d1a39218606a80fa8fc316840198d091b160be410687e30f8e367426a8d191b291a0e2d0803307e606dc0df83f507e20cd46938b4f1b16369410687e30fc21f1c4128851082e1a0c4308b6916d606642a283b516dd1a0e6538d8b07e232d41dd83b31b3a1a0c5c3853f1b3214245c04cb581fe3422653c44707e6329a5a7c44707e60fd41fb8d8f1a1e32d45a78d068d0321440fa884107761a026d9c5a11b5f00cc1064cb98ff61684019806504f2332465c80d505ce1f126c7c5a1006608346c3c0d5233d349e6938d0905fe36926afc20b05761f763fc87dc9a5b074496d4d2785d20b9c6964d178e720f9a662c00703e932d69cf8d169937206c43b4b4f87162d3c64d8b68994f0fdc5a78c9b842e2bca54cc6d310f321dc40d834290cb1e241a1486187e60fd41f88b6916d60ecc54c406580ca07c43fdccbf04fa357a262c27d0e7d07c613b807d84ea33ca032c5a12706111c26288610066019403e8cdb1972035c0f88cf9196a1fec66641f190c21314032807d197200cc17f938319b6111c0f88d8680fb00cc9c1844703e2349c03e8e111b1e4e0c70880d70066111c71e8cb51b761fee662823326ed01f6019844710f21b0c43287fb1b5e329c1198235193601f41064daf85f2331465a8ddb050638fa653c7fb26f121969c182ff088e07c443287e110a209f433f865b1c2d21e60198879194e36bc17f820b0fc61f1c6d9817101fd36ce33a81ff07e60fd46c1937d059936be653803307e60fd43fd8cc504161f8c3e3882501fa105c0b8843f1b060b546d1c5810af217d26c1c00f003a0272662c3f307ea0b5c17982cf0cce371203ec0350fc6209420b843f00f6010c03e4ca7888e08cc13e8dbe90f300cc1fa83f110f21fec1c382d70f8901f622381f107e60fd43ee87e30f4e1f1c03e80fb01ee0b5c0b882cd001e0272645c5330a8d21e69c1887904fa385a3dcc41700d3491c261406590c2111c645823300ca01a465c4065888e322c11980bf00660bcc10587e30f8e1ee40328ca719891fee06887fa994f4e0c0648d19194d3316223803304660bcc10587e30f8e4e0c68c8cda991700cc43084c52706360c6628cdb197233346458cb519f13316034803327060fcc1fa8cc51b5e322c6e28667059e0b5c10587e3104a105c2268db2998b4e0c65a84e299170bfc662820a80d302fc22380c91916011422880689b07111c11a8d83197203246454d83888e00cc9c181f11b06336c6668cb519f2363e17f8d87998a219265ac3f307ea32d26c1c447046a361c17f8d829b0f032464d4cb58cce0c3c1674c9b87ea0fc464d8cb5195e1b8418783869b07111c11a8033270608340648ca7198b035c8cf4065808a0192430c4c510c121a615685f290c30fd41f992fd05ae00cc43483f507e64bf418682d719aa1954881886119f2333433f86cb19c121861fa83f325fa0c4418682d719aa15e42c091030566361c3618cc510c236a43658dd290c31b0c01988610fc6209420b843f0af2160413e85f51c71331601984471c7a3314119820b0fc620946c184169b0f0fd4881803307e64bf416b8cd50caa111c6c3823304161f8c41284170cfe11347184d8787ea0fcc97e830d05ae335432a82b30cfe33126c1c43f0be9131622383f307ea08dc01984c52206335497e865505ae0c3442587e110a2360c67c8d651999360e2e6827d272e19fc71f4d658d9219fa262c4c51972349e13e8d26898b13140198447046e212c3f18825226513160198447046e4e0c1f983f505ae0bfc16682cf01a219543338cf91c3a08243ee8831098a144c71f93911c1135261fb83f1056134fe1fb8d2187e245bc1584d1981ae03ea662c3f51b8a440c6c44447998a4e542234d138b0e09923fdc0d707e60fd49c182d50cce38722cfd17b082d01a6016841722f601a2223ccc50b3e35946a484470ff6360a414c8290f9532863d491388ff71fec13b8dbe8ff74e6c9ae8ca103f20fdc1fa922905ae08ac2ba8229002a010c8c28d3f06361fec9128d128ff7) (ReplayFast.packedGroup 6 0x17349de8d2b1ae211140538141109634d46a686c509d2197c06d8068909716640198417103e209c41887bb254e32a464c87c989d24dba362c88f192103ce6b884190b9a0124695827f1aee440c1a28d69014f1dc42e687630dda111471787750ec6154c2ac85cd0ca6370c36780a6809316646b884451aee10642e68031082e209c3e487e5271636dc23086c522fa199c988804901a2035c9e88d4d01e6212c1208db1068a106e18782d0809345f42cc8031082e208c41d88270f92207c0788d771ae247dc16b804905f2106c8dc8dd1134309ec70d441b838e06e49df404990621ea42b485570a92155463d8d4d09d246e420d84210a1a30b44d080488d8b35c420c85cd1b6e11849c584450b3200c420b88231076209c3e4881f18fe47dc16b86c526c6355a362cc7f1ae207bc17386c498ff03449e693d48d8b31fc41887a90ad2155c2a485551b42365c27491b9083610842868c2d0093130c36280489b4313546d04d579ae236dc22285990062105c40f88311a6a035470184d51aad36de9c585991ae211146db8d9b01aa47dc16b82e726c635426dbcd77271601446b884450b3215542ac917d0cce4c447078d5101ae47dc16b82f31b6e0d1466d82d10afe00746fcc47d1bf14efe36193bf0291380e1738d4d09d2380a9eac0d701aa365a9e9c0d505ce47da9e8c0ff01ee0b5c06880d526c64f346cb8d4d0cce0b4417983451b611d5628b87550f614f3e1bc8148a79b155c2aa93cb8cca134a9e4c4a500cd4f1e33386a481fb466407e53c584f6370a37dc5ad0646084a366c5ad064600f41094481890234d417c8d8c89030b9c1718d3c814b10149d040498df60294024844b01ee46e4366815903a606bc240884ea77f1dac0e08051068a336c1c382290b020b3c2028de0a73710141c3513784ae4ce26f0c293075535c66b88de11b5b155c2ac939a9ae335c46d6802b111e44dc41353a1868a0e1a9c5c0f11c3944de3f291369bbf0c9c9b14d7f85f235b26bbc5cd04fe35fa6b8cd770afe155c2ac8ddf2422331c9df8d709bbf35dc2bf8cc7277e377a6f0c5cd277935de6638e150aaa15648ba8dde9adf0c8c9b14d6b806a032403d4d698b9a11822b4c5b10b6a16cc2b48dad1c2a35bc6958d771ad24f340a08d6a9aef16c42da85b30ad236b470a8d6f1a5637846b593c924ee136c6bb4de19c2a4f126b7c5b50b6615a46d68de105ae16c46b7938b274249749b1857924ee0bdc1758d6b279635a29c5c2e705e635a49c58d6a8ad317342b48243278d4f366f085cd05b64f1a9e5cd6f253b0d14168801719b515a62e693bd274200ac4478569253935a62ab85591ad14f266f085cd05ea4f1a6f0c5b30b6a378496d420b8486082a913c017045d37862d985b50b9a378493b9227278f4ef49d053c59ade4e2e0288cdaa44f1b1c2b4856f244d37862d985b50ad2155c2aa93c51bc21364332938b09a6114c06891f6a78b15a422993c509b648d49c553c5897a4f142d985b50ad2173426f93bd27424ec412181411b594f162da85b31ad617349de93a104824b6c2b493b18066114c9d852278066489a6b4cd91242235a26f0c5570ab235cc9088de0a62316b418b925c9b5b155c2ac8ca32422324a6b5c5570ab236b49088d6a998f155c2ac8cc690d7011498847b590d61ed29d0c5570ab24e829e1c5570ab238929a3c045268d09fe13e827ea7830d141674d2b997a09f469553bf8aaa1564042847ca77b09d413f8cf6a7770b441d653b981c20c54169857904254ede1398d10a76709cc6ee53ab8cb619fa9d4c2d704254e965ce8416a4e749cc410421f8b6a011411e821ea26f166c89b53a18b6a16cc9cdcd312422350a913c453244d4e560ec878f06862124907538b8aae15642da85b31a0a484468a537da6fa1b243638db6a6fb38cc3678dc6a6ef166422b82430bbd4db60288345052608a296dc5570ab235d49088de4a54f090c9d652778aae15646c092111be5379e07082d29aef155c2ac85b50b6635dc9088de6a4e71eac2ed51bd8cce038418c82d2a3170d14881484d90e22132714c5530aaa1cd42a34e038cbe130a534ca691c053856029918a9bdb16041684a6994d238542ab85550ab211dc23a801d19e3161c2694a6994d215542ac8cf1010a11f42bf85570ab238a45b78deca33f136c39f47a78cce0b4a053cc2b1879029605280a70f4d463e13c8196a2fb155c2aa9138a29f04640cc50eb87a20b4a6f6c4e91bd938c60e381b900f20532625d19901ed20e641c882094d3312c1568a689c3b071c0dc814694d3154c2ab85591c3a29dc24b8a689c3b12c42a985570ab2126c6244c4b9896154c2ab85591c3a12646244e1d895e312e2a985570ab2319424b8c4a99cb1e341fe4cdf83b21e3c37b83bf26b21ede951871880db1edc0364cd78a0e142459b485988ba32b213fd17d04fe136c675427fa2fa33946788e310b321d8c3b88cfd0dca1b1c13f82d719ae489c01990eb198621646694cd78aae155432a865b19be333e07184d290b30b5c7188599229e0c546678ccb19ae197470e867f10a2215a13fce310b3228dc13f8e1d10b2209420b888f006632248998cc284ff09fc66982fb198616ac96a427f99ae333c13f8cc304860504644517d997a33c40188e310b32105c41387e504f6334c13b8cc305f236ba8a7c2d70642)))) (q (q (ReplayFast.packedGroup 6 0x47faa78c5370e7950a61e69428a9df0f84a76c10d066d521615f94850751506ea0d911a8d3f0f8c34f54eb87c20cbaa74d4e9077e0f044fb54e994120ef451c54e783621592953d2a714a551663b794591aad53962638546a9c7038c26e54e1a30e46f426f54df8022007c04e538f80164e3aa6ec3b91561527ea4f84970952267aa1bc7690ede50da95ac3c11b1d081e95a8206a9b70ad440654d9876e2f6aa6bc3b717a1535612e8090a9a71e9c8c384e2a9a3022ca5954cf8b0a162c31e54cd8f120ffaa32c41128c9532e5608bd70776307a5f5c3b317d553261da8ab0a98f170421e54c5899e14caa61cf5105d63edaa60c66705a151962099465297f02c424654bd8f0e1e2460d54bb85d23db2a5cc49915ad4ffe3c493fea96f02b402f4bc18d521aac5e054b58786308aa59c60904c952c62e08434a94315d4a5054af85c6413a5eccc2115860eec5ec54ada0fe3dc417590428d1b0f8c34691eea887513ca214abb87620ef41df8abaa957005413254a98cce51f2a52d30b028d26c64d889a3a94a52a428289a2936326c44f154a98a125292a53c78d188126c64e58503136152964e3850713552ff6284850517f9528e60e8503182d501ea0384af0932302aa50c5770c79527e4dc8495135552760e883bd271a51aaa4dc3bd077e2bbaa4cc1d1077a4b64a3554658b065192a4bc3bd077e2bb2a4ac60708f126364c688e1077a25028d1c6672345524e040807f0395524625884971429523e005800d0179523650b849d1429522e07483950599522615a92f2a90f2d142818b38a7f74fc49fd548583760d5aa41c4df09ca19943525481882a1372a3fd44d09b951f6a2684e2a8f7265424b898ea8f304d4a26835aa5171bdc0ac928aa8ef173436a54518a765142a3ac6a10e7d51ce5b78460a8e3085c15e53938ec21dbc9c9546f8b7217caa36c10302224cfaa35c1d1077a0ffaa24c375289151a62c085870c794a2e0bb928b237d458e3bb87690eea1dbc8ff916303f607f4a31413186ae0d540989166a8c7518c1ad5467899213f2a32c5890c79518e0dd83aca8c305841e7945f857e0ea2a2ec1f903fa0d52a2dc5b90be1203699d83bb02ae2032a2cc4232879355e31b8d56a8af19d42715455858e0ea2a29d44f0b25514626693d8a89f105420884f8a89b07f420a86710b25512e094837d23955126161928ea88f0bf47f6544585d63ec2a21c13309fd51061598672a87f13248d6543d899213e23d6c36b26b1048e09187aca87702f40e5543983a627f2a1bc53303761402a1acb5d092e2d6aa19c6f702b21c64a18d28b02ed1d3e438885d0cf21d3a511ca23092e28925b0c4b109362d82a17c01d002e02f2a16c2bf225950ae09a835aa84f050423551b78ec21dbc3724e1b9c3646dca138ff48e9f1c5c3a786d2a8530b541994e1790ba385aa13c2eb05fe3ed21ecc3cb07b20b4aa12c1b10a5d21261e08848a84714fc272542183760d6a62dcc5b092e31d28dbce1b1e9d43de8db90f680db00ac036541f8d4616baa0ec13506b1506e0d984fea7fb03a49fe530583a2398e1e0887a907f20fc4094d8f82b249d4982417d83fe363c73182e71d2505ee0bd81a102f91a7e3b487610d3d506626a9122a82f500c02e863b271550565ca8a35094a2e7aa09ca19142a50462518a16a81f0164117540d870a17daa05d18706b5502622684511cdd501e60d8497181950160b683aca80701748b347e78fce177253fca6f092e29faa00cc0d094a306a9ffc3ff19361b5287bd0f71d614ff61ca82d2a7f704ec27f520f81c20b42424d20f109220729fcc6c921cd4fde07384d2a7eb045419b4d5f88be014c6af53f381ca0b429f8c05308714fbe07482d0a7db15e42ba834519b6005c16a53eb82ba03ba3a3c1f90e8d1f7632f87dca61b153c98652d383fa4b4a6b2c5971ac93aae0ea8eaa8677019419d53b18b324ec29aec1d302f14c961ba9324a2834d748a0513f87ee44fa9e6c5b9279936de0748db68417166c10546ef87e61bba3f0c3250fc137162da8dc4a45307dc914515987de4562110c23d04414cee1dd933aa4ff074493f53e983ce45aa40ec78f10394f9e05891d8a38b1e5c8e253e5a7ca4f9c4c383b311ed4f9e1da83c111b14f964b9899b077623729f1c59d15514f8628d847aa7bf02d424652fb8d7e4bea9eec5b90b761de26cac5bf1b294efe29d93be86831aac1a053db84ae38429dfc4c727b14d569df9354a7b3058c29753d78ede1da433991fea7a3160c2bd85ee9d5311442208ea8a77f4efc9e884a1097231529e8d3bf14da127c53f53cd8c02168c2c953bf896e12d424e8a6ea717170421c532f80ae072a978c4a9095a12ac53f52a7981612846004f8d9f1a3da41708f4c9f1b0be41718fb09d570fec8b8888a9c1f11447074e2f86ee08aa70dce1b20da0bfc7b54e1b85d20b9c7c64e0f889e11047554e038b4e0f8492e4dc3888e08dc1198dba9b6f07040df8da1a56e0b4a053c505014d35de2a5854f18cd35c61d883b315452a861d883b3154135a615a83049aaf18cc2c94c7f8ed220ba63dc08d0a4611ea570c7910dc922460f18891267a2b4e2aa92f0911f077c207484b8d361baa362cad309462b82079c1d302ed029e3c3932e80d30bfc1758d348093173413f8e2f01e617340248d2b09b235c413f841908c2) (q (ReplayFast.packedGroup 6 0x1de2ae2c5ed0ca5045e0838117242952964e389c500c25292925c0a92495570e2d185eeab831f3c40983faab7f1ac43578592a9e7185ca7955bd870617daaddc37d228556e635995b7884646840e18490ab6b17b46f448798bca56d2053c78706da21e405355b58bd645a2ad9c7910e7956c62118866ab5f3afc1758ed2a72f4e5c51b401f803e11eaad6c4f500b610eaad5c6b309fd56a63cd855eab4f17143bc55a5a7ba17baacad3572b29568e3cd8564ab43175470d559f83aa0482acec5d315fd566e0fc82a0ab33004400c807aa55b4ab41ad53cb89ca4f2c26f443780ae10daacbc1d50801565660383b117c905160948144ab27043c0cc55918cce0b52ac7c07b009a014c248558d886a562e21d8057105d5626029807aab0f182c23a43d787ae0dfc44755858eba1d9c37455838a8a1d12ac0c5e30bd245a2a05c13525f6448ca01940aaaff07941ee91ccaafb1a843a2557b8d262b82abcc5e70bc245a2abbc01508f503fe094835a8093012453440f983ce4cd2001c0ff000603e2ab7c5bd08be17caaa9c5a30afe180c8c485f0aa7f0ed4546551196222a441d98b1897a72afc5e983bb1821532e5478b2107762c3a576c3b515d951d6a8894ca898b1da43b083e328ea13141f182770d424fd2554c44f0882420a014c029155151b612e946ca97b1684a9f54678d6e519a8d1c31723451e163c294bca87b1adca1e53e3805a4f8a105c02b041554de3cd9260a8931ae4a2454518e0e5142a1fc6b7287d507635f941ca8071724a0152e78a9a4b9a964c3f7259154ce3508336a99f554ca67836906e22eaaa0bc5c3282d521e08a84e499af335ca43552da11e3efc11b9012a99f2edc1b28c04a8fb191ca9b5095a12a090411d8f98a12b3fa4119902a9f3708ec1208f9a9f83405484a82371f81131615684c52a6551e62578499136d50d612487e910294e2e30384748d2b40947ea82372185131634a84c5028218dc30e83e30c0209dc9c5830f28f94e2e35083349d6f51e489146958ec2498475b876f2ade54dc34a84c5271648f44d8813b028209dc262876f271648f41f18777018a0a94a6788910d423bc6271913906693ade3b08eb724c255926e4c38b1b913ade3b0926106ea55bca9b835d0ed213143b0877522820aa43b786950c4254b406482a52a3e50d48778ef11d6e085c5da5575889e42e275bc1d91d6d55ce25189aca717014c9c54eb79856175475b55718276072a31ec5b90c7945663fa9158aadf01e4262556d88464beaab5d0b9203e08dc7e75569842e3bb2ab3c4ab1685429e220844f214d559625584a9092a3152ab1c0511d1955860dd852eaabf0234294816ea8db05a45a95465a18a409c11b8fd6a02f0f8c8f744c5855a1312741ce8306ca0dc45e444c5898a0a940f1951928ca45fc0678147299e51b2738ce71202e090c11a902eaa671da43b09532aabb170c115555b84ae2d4a75bceb72a41556680f8e9f046a3f3aaabc4af132d55568078e95046a3eeaaa9cb19165a0d9c58255518b72169c2f94e499caa08ec724554f822a052aaa6c5a728b5552eaa68fc52a9639d2aa6d54d2a9608cc743554d9d3608d480c554b847e08e47cf4f959f2a40c47f982351d713e567ca8e75046e3a1a7cac2431f293ade431951c9d0730741b48bae9ce33a0c73882371d6d552677182351de9551e11f82352035551611c8fa0aa87392411b8e54aa833b8c11e8ed0a02f3fbc11e8f9a8f6736cc2d080330f653e762ce8ff49f2b3e7c11e8ff2898b1a841f187690ec21312742c42708c539f619b8345066939967ca8e7d1ce6399411d8e6a9cfb39f412082331d0939f673e8e989f2b3e541228239047e3e727cad0171f2a08f47e15017848608d480b553f8b323fca746c5c322cd39f611b8e7c9cf33a3411b8e78aa7b54f47518e6d046e39faa9ed53d1fa608f47cb553d846a090c811553b864a051aa9ccb23092e2ca2a9bc5b92a6b168c2f9553387c651d2a92c3b32a4954c625789acaa5f12a425589dca90f2cb459485051649335e66b9486aa5b2cac59184a3165154ae24b8c289fff2cac2578b288d2b1a545704fa788a2397a7c8cfa7047a090c7c84fa79f4e08d47ff552988a2113c7515527a2120532a8fd51f095e12ac600552582ae34b2877d0ef1875548e0ac80f2aa431e341a1551f980612a460d551d8f1a1912a8dc6950dd1498e3c6864510c6498aa8cc1b30386033aa8bc5d30c8954562088466aa2710442315511aa220ed41e08ab4aa232fd41d98ae8aa1f03b4271550d84ae05841e883aaa8631be40ab94310e3553169848546985730ac63a8c57093e30f262dc16729892fe62578c5a95df2bbc1da83c115712bbe57783b317f150a6a148336a6a7079c9a9550b8b524f1a9f7c3ab27de0e9aa84c3e522b9514ea1f945294b353e452c55078376070c0489108aa0b1ddc3ba860904ca534404381ca834f0d040d38390aa0714e439e550182c649a2a7fca2d093a28aa5fdc4a517f5202652c83c314511d6e15a875b10124ceaa7cd4f913fa0eec52252c78a6a4b1a563c3b707722b1a4fdc3bd076227eaa7ec03501394a2e1e1928aa9f70564a4c54f9876a0f044fd54f7893631525acc6010c3d2d4e1e683aa96a32d645a883b916a553d67b8904305ce3eeaa79c61d0b251a7e2578a548d1b1da4346861b0d3e) (ReplayFast.packedGroup 6 0x46c53a848f098203742a7854b0846109c21289c5099a355c2c9846d105e06d40e180b51c02117ca528ca499f71d842454c95884649343b7848a98ab059c012411b992a153c2a58551189229d424780dd19f611ac23185bd0856046a239c383029504ce2598c548237152c2a889b7137237342a78c49034a2e8426384dd09c64efc5dc853901e22b5c62c81331bd614cc62d8be702d60094406811b056a2e4a099c5510a9614e462c89b7137237342a78c49277e2b5c0788ba11772131c0d291130a4611cc23c85870266003c08d8b9305a20eb4a6d8be6826715442a589b9136e153c6248133004a13f408486b3172619e462b44738a9615444db89b90a9e31242398cefa87e164a64ac5510a9626e44db854f189229d424784c101ba131c27180371a96117c7008e3b192a33ba6a5c4c7287a4ca427d87670d7606ec099859308e614ca53ac5510a9629d46138de30a96154453a8c271a9616f470c4d4b8a96154453a8c2727e232aa53ac48f14ea131c6a54e2d9aae122c248846d0386573c2c94de3889a11046f14e278f321de4acc8dcc9c4718bca374d7d8b7a4e146554d4b8a9e152c6a54a758a9e152c53a8d4b9a9630ba655c44d08a232aa63fc1bb038631fc2994a75891e323c53a876f14f71da4241935109f929d60958c8f085e104424780dd0a9613f43b386b7107220bc236859313523864647842f01ba13f435985f4907306f42428532891f15442a6854f0a96123c53d8c5f189e323c41c8c331afa2d9453a4d7d94f6123c6164a758a9629ec2a6848f0a9e317c2a88c4f191e20e4619842f13a2274c06e882f1afa13f43af86b70d66164c30284ab14ea31b26bec54d0a96153c0958c5e991f13ec27c81c30ede1242628c11509c530b62a6854b0a9e317c3b791ac94f7132453d8a5f8a9e153452f8c6294f7123c53d91ac984b4a941ff4a7b8ebe48ea00fc01f0b2529d62fa8652891f15342a78a7b091e29d42648c6294eb153c247854d14f6297e8c08c130a9e15349378add07821d4c0d292a889931e5493d448f891e037453d84c914be079c2a884230a9a49bc56a918118121d4c0d28563191e314a52fc1e70ace4cd42f884608993132488d8761241a16042bf85510a9a153c62384d3084a00744d2c47b091513262a8854d0a9e06cc0da91ed188e109431b8490891f29ec6be8415098203742a8854d0a9e29d43b0879b0f3e297c6288c2d184a2694264848f092210bc2f785930c0a38ea628c0dd0aa2153470c85ef0b7a12442558c509c3313047134a7594f635f48c080dd0a9a498490c911b24f6297c0db8e231c3218bc4178491095a1524ae584150a9a153c45a8a7509e610bc8aa87789c4715340d5874d17fe30e456483c11a5938662a8854d095a29aa52fce1914be30d270cc4ad095629f26bec1b522361e7c59ec5510a9a2cf42558c250162297e2598a5e967b15442a68c51186a02c42568a7c94f715342a58b3d186612ac2568c6d055a29ea5b2c0b1095a29ea59ec54b0a9a27442a88c4f0a9e317c20a80dd10724bec4338bc516ca516424584910386022405c95cf08f608c43028b3d042e35f2709c48b091a1dbc0e185009bdf14ac2968769257137ae0b692949b9f50dc2454dcd8e0e1c2c2c94d5b8c5e20ba6a5c4ab095a31946a2c2ad14ed350653b84b318c934a62208dea9a0302c42484cff8aa2153c2a58c49185e12ac2568c6527ce29da641c5490b7a1714641877899d31dbc241850099c754bc4d44cdd8b761adc2c94cc18b7a17d265dc293280532ce22484591bc5323e1e092a898fb18142c944c1889e31f467d859719ea130471a803304ea3582260ce190b2e38dc26b8d29006213047164c7d99f609f42cb8ce9191e337471a803318f9323e2cb8ce3098200c465d4c7d84ee09f466048578c921de241cc5510a9a153c2a58c5f0846313a2edc7990ca515be2b785da906718bcac7482b8a6a5752285c83b10ad037667d8d5b01ba38dcaf385950b5635540198e230983153c2a586c70a16105a06eccff1ab633ecaf3857d0af615dc2ca85491b9a20e471a84c1004e00b4018883310564e2463e85ab1a5237bc6428cb31c0a063caf780dc98fb15f42bd85770a9231f46478d011a823514029818f01bb02148b2802501ba57aa41cccff1b9a15dc41c85ab1a964e1c6a248398aee57c2285c8390a15373666085ab19e933fe6ad85cd19f6579c2bb859503fe00cc2d78e3519fe0bec17f8e13050637349c38dce99ff165467f4e1399ba32ee26b8cba9ab733ecaf385951ab600cc71a8e12abdf15442a7804300a610746f74d5babde38ec2d58d5a9c6b105c92384c09c2715dcaf885a319de38d470093871c2557c671b8cf51c0a4e1c70c55ef8b46169c6b055e7abce57b62278e27889a389aaf5c03522ae121404285230396031c04e44c18cb615342a784c0abd3021401255e78b461134716482d907620b2af2c07f010a20ba9c4c5510a9e4e22af1c0e30049578635991ac9c831e7c8da4cfb9c8233eaaefc2d70f65390613e8e408577197c15d51cb80de472aaeec4bb094e2e4aaedc03900a201eaaecd39d105d575e1fa86b50ef14a4e30a92929a13023c68455d180ba5742aeac1e70ac1574e2f385e10b2557462e48438ab9f1aec27f55cd8afe15dc2fa55cb8cda19a43bc55c98b7e08baae3c6630cc2))) (q (ReplayFast.packedGroup 6 0x169441c8d611c7617549d883bf14e91526038848f064e1e5428086c30d4a0b5c2a684c109561e8c5ff879f0ec22cf4694882f0bde4dfc41c8dc11c760c8c2ea93b11ac11406193854915ba14022a4c3270a921d842a6854b18de1e64adc8c6d095630ca56ec35d0a922a663af812b03ce57540a4871589ae46b2280c3270a0215262a6854f0a96317c3cd8c608a03140419387650ec21d74038854d0a92152c63795b9223e1b7c6198dbd08b236d2280c3270a9a1e6c3cf8c73098212ac61b448f864e14043d187950f36123c03886670ebe19d43a9854d034a1d342a7871518c6304c6308a9914ea0d741b3928f17792a662a6854f075e0f041da8add21f62fb253ac7192546533241cc0710cea1d5c0d2874d15311c5619380710cca1d7c8d64501891e01c433283270ebe15342a7854b235a317a247c0710cca0c9c3ae848f268a14bc9ec81b103761584038868b0d1e199c3af854f0a96519c6348adf172e2fbc1e18d9f1bae0ad41f38bbf080e0d5a247c32700e21cb429a853b0d1e1a1ca1f8753035606942a7854b18d22b7c5cb8c67078649d48df4483891620e4417432780e248ec193848f0cca1984241850118fe13f2280c0710cca15246168ca4890701c42478665064e15246528483191d13de1358e10891f123c53d8071091e16a42d291b52bce15f42ba87150a020c9c91d85490a96146c2918521191e29d441c8423190630ec3b984f70966072c0f18a60891f0c9c38a8b65247615242a5848f098e323c2118c8496cb105420984111b9d123e6ab848f1c5a37342c9846d105e07248aa87788e2b1404193923b00e215342a4854b13a6274426a8c8f084610bc61995ed2bce355c2c987150d66573238ac4fd03860714417860b0ef11406193923b00e215342a4854b0a02274438a8b65085e120c6528cb296cb0c9c0388b650cca323a5b2c54d2476152c28089d313a20c9c5b28d570922070c38a80712b9e32ce63e8e3696cb01c42a6854b0b4a32cc2308c328e2b48ec2a5854d0a0227444e9832700e229ec38a8e13091619946ab4715864e50fc91d850114f6152c2a689d113a6355c2a58501247615341938423105e2d946194501864e14042638dee8a030c9c91d8715037a121c97c85008e2b0c9c91d80710a9634a438a87670ed2198c24884231906321667182ad1c69320e0388c7d19091c5619380710a92131c29781bb037e33a4ae387790d661c542d48e368e2b0c9c24884231a5211b4209923b0a96164c4d48e37240e57b2193d23b00e215342a7854b18be271c4e28715064e31a434587030d3a355c971846d0b2633fc24884251906113c6174cff8a96153c91d89c7138a01c41938c690d3a1a2c2a68c5f0e2a1c0c6ab92e308da164c2a481c9090a4f742308cfe864f48ec2a7854b064e319438984b314ee02c4700923b0a96153c38a83270e26153462f807108da38dc59bc5a90c3d22162a5854f0c6e12ac2598c2f14ee109468043278e2a48ec2a5854f138a271c2a68c5f00e21d4c0d581a50e9a18bc94a832715be51440b18b37110a046464083e103313206317854b0a9e06d40ee849114ee10942568c2e910b271c4e2862f252a51440b18b370e2619d45cb86a50d62451c5f7888507721c5c43e8889100e206c1c88401056a30545df837b111d2cde6e6859308da14c2442c5e104f646d2193c0710e261c5491d854b0a9e05c464088851bae081415583e6840b0c4c1948327063e153c2a5869b18ce0b5c1ea8c151a4636e46aa8d9f06e208140178d86910b152c2a780712476153462f8c810e2618bc0b88885252a1c544e289c724ce451c23695bf0d4a0f346eb4715a476152c2a7854d18be14e429d8c6915be1c5459b8c8187820aac60a4b3780e248ec2a5854f0a9a317c29c853b0e2a2b7c63486750ea606ac3a68719110e1f4c9a48d44910b153c2a58adf18d2153462f85490d1e1984ae38b97228e0fc41e183e719011c5691d854f0a96153462f853918d201c44e289c70cea1d4c3a68c6509661c5453b88850162217c700846d166e50f46bb86870d2e56fc6ab937f190950f63ac874d0baa1912a1bc423191d4f7e331866527b14efe0b6870f07514e261c2935183ca103a6becde31afa57b2994c5bd27094ae635991a0a52b16a42d28652a2ab1d9c27988388a0302c40e481c30a921de42808411085e1214211854b1c6a29ec6e645018a02149c2454e35935212b445c4e19942e12cc5a14c858a9232143bc85211c6d38064178a7b0c5e2d647024d298c6e10bc2484cb3996634a263ec4130b5231f2652d5c70cca19840e284fc94f701c42d48e0494eb1dbc53d8c8e89831d843af95b6891f16042c2842f1c5901c6038882b091d046e29a855e81bb0e141584071823629d424780dd0a9e152c26080710822108c2138425138a373426e84e3107214e429d80f118d22b7c652846f0a96153c4e2930a994b153c2a589c5034a37ac4178bef0ede355ca20880c80e3130408d848f00e211bc9ef4071891e037453a811b08c6152c2a78c8f138e27142718e010e0e00dc652849123b21dbc6328673096603840388a76994b153c2a589c5138e3292700cd57091612442378ca581724c2a260c11b14ea123c06e85490a9e152c20a84c108c6131c4e284cf099a355c245849108de14a428d81b503922ea427244c1882a) (q (ReplayFast.packedGroup 6 0x128c5914e01876a4d2a6fec08d08f937ee2e286b3270937de24e8b9e9bdf398c1e08e171025378e30086030ef1375ea49943a9ba716849d34dcf8966126450a44298852370635f8eb69b7b2b1c4394db99f123d341748f689b6b0bd417690ba9b3f1c8439384e49b331cac39884e49b0f1ad49a14bf7a21e1d325eccbd915db2bb455b83c117ed2bb61d98aec9b0b3cfc3638f409aa715dc6a94d7d966612945a14d7798c603b48914d6185e6320a6aac12f18e1353e04380890c21352e3b787610dd9321605a8c848d231a1434885929a8b2e7c2588a349a833fa43648fec9a534fe4872437b8f3a0dea691c1d7024133fe1fb80b3011a072a5eec3c317b933d626584e299df04bc27e4cb98f2e32e245ec8bd093626ea675c6b506b533a628d854699c7151c28d84e298b7316c2a34ce19e9e33161718fb4997f126c6054cb3882210a46774b6189362cc2511cb61144532ae7e186c71f8d19963328c7c941b28441b38a0c991f0e2c6628252990b11c44174c838b424ed2640c735166d31fe31794c698e31acc27e4c6f84ae0a825b5c36916d531b6094940e98cb47d40014c638d7e50aa62fc1e502891d363a6921098af169c8c24c5584ce0a82629c015001a01ea627c60b0a4211ea624c5e72b7d311e290958698730ba417d82ff1ec530ce61982e705f24162619cf7d05c23dba617c1c3036a01dc0898146985b1ad4add4c2787664992557c157077605e2218c62f0862124254dc79d27111f768d386a485072a6c55d8ac7155d09c671582771a9e38ac67082710506374a138ce2b04e236140328d99006616841c587dd1c1a37dc30293871c4130662d393a8982b0ad48214c138aae4af2604d2b705a92ffe2bc861e97e313949f084e282cf059c267852c97df0a648b34bed879a4f6a5e2c0372bc52efe3c181591a592ef6384945496cb1c148c941a78772069a59ec37122a51dd63b487750ec24f748af437b86f61ad43764ae58baa092215dc0db05752b7ea508b5895bb1dbcab1835895ab181423d433b867632fa54cc1fb03ee0a1253dc5991f3929de2d1861f14bf15fc2bb85f0910b160c2bd85f090ef16142be85f090df162c2be861e8ea716242bd861e8e9f07ecacd474da246441a369d2fb280650722f7c36d077e19e418242c185820d4a2aed2cb032915461f983f5061a0b32297d4f30e7d120e2ac8ceb0aaa45d46fe443589762cc2193c78306da21ec40a874f1025069e1b182b50df21df433c81a710fa1c620d3c7ff100e069a0d6c1d30ab906ae34b86870b2506961fb86390ef1066e0ee8099033504ce2de843480e304cc8c081ad00e219d43a985510a9a06ac0d2874d0a9e0c9c6238c09090617bc629852f22361d7c26a91ac8bdf06b403887351c0a45d467a452f83c22b54280c3c10409120eaea8132864f20ac099c1ad00e215442a7854b18920c9c2418ad70da617bc21584290266357c2a8854d0a96313c4dc89b71b9a153c6248753034a1d3426389b9136e19d409591ad0d66315c437852f09b614e40a3814b18b207941ae8501181521be0b5930b235520e6359929e82670c9c0d685510a9a152c62789b9136e153c62486d30bde10a46e6842b00e2131c235943f235a01e403b875f0ede29b43ac853318fa194c099475982d631523abc0352bd117be2a58551035a17ba369c5510a9606b436985ef8bde309a369c54b035a154419389b9136e153c624854d189e118c03b8d4a8bdf06b465595ed1abe378a241c1ad0aa215342a58c4f0a76120a2a4c12b091f076c0a3448380e206b42a8854d0a96313c9ef8163064e26e44db854f1892123c71b848304f6066c88081dd23da43c2247c071035a15442a6854b189e4f7c0b183270aa2152c0d689b9136e153462780711c6e120c2bf91651bf5120e6e68c7d0a610c9e53d80710b5215dc0d6916519e9081693a8718835b0c9c3af8205253e06b2102c54f0a9615242f789c5138e06b4247832709064bac2368593110a31943c983270a92153c2a584830bde123c4e289c7035a4bac2368593110a31943cc80710d4a08146408163023206640cb82831c6d08162f7848f00e20c9c2a4854f0a96120c4e289c7035a4bac2368593110a31943cc86a518d21e8460a8adf078208146eb44838bde153c2a4854b138a271c0d6848f064e1d843ae807109aa120c23685930da635f461746d38a920c9c3b0854f0a96109424884610162178c6a045ef8a9206b419380710ea606ac2a7854b0b521694af38c2f08d638dc3968c690d2e1a8c29d8c67172e2b7c1e191bf110e1f4c03c934914ed152641581ac8a030f0453a41ad864e06b4280879514be0d7454c45018a96153419385010a9230ccaf389d10a9e317c361875f247a10bca2995cd2bd915262a6854b0a9e130462f41ad864e15342a7854b0a92317c0d684c1186506b628086d310ea217c2a4832700e219d43ac87530a9a06940d6874d0a9617bca8b8c6c8bdf1e4c3d08c710bde3062369c0710cea1d5c3a686d308b21b422f7c75d10da21bc43b87ff10ba206c38b9359075e0f041da8b9915ca2fc487d946105660d045e245498a920c9c3ca8a5e8a930c9c3cf854d0a9217bc2608c348bdf0c9c3cf85010d8610fcaf38de32bda10bc2f74549864e1e8c3ca850100e219d43a9854d034a1d3426084ab17fe30e42a485ad0b52) (ReplayFast.packedGroup 6 0x200c40d92f3260a271c7bfc54111cd3d9e4b88cdf1eca259c444854110364c1446b480190021ffc42e8811103a3d944f3854111f207441fd4f658dee1e0c38c4d87882610546f5853b07cd241e16b91f30b1a15ec39c86a50046241a4a3c81b2609246e05182d70b1a008c20984151eca246c16882d31bd6251c4e58d870d6a3d9c7ce81e70a8d3d9e26d93410a8d251e7b384db128e3eb420884131efe0bcc84049478826105427489471fc210541798ec89ecf104c20a8f671f5e13a486b4faf8822104c8654f678822104c7b38fad05ea42027d6c41108263f627b3c413082a13a44a382f51fc1251e20984152109246e0518411082a3d9c4a387b109b63e2417a891a9f13104420a906309d241727b3cf650146104c4e58f6709b63e2439d8f171dca0bd48304f8981463d944e591e312be3e24453835f1e013e264e78f6701e2239c1e382a912f622cc0e7880c9ecf3d9c07c89c69ecf47cc16b855b0e72104c20a85471bd612bc1f382ab13913d9605182d7075e16342bd8191031a150429d854523e61a9433a8f65128e273c4e389c30f023e7437b895f0e3221f4403930112f60f24453835f19bd3d962c6802321d5251e2088415097e1ec4179891ba08a13a482347b1882210547d784e91f5912fe20884151ece13a47b240a39f1212fc0c880a3022a499c4a240a3875e16340118413082a3f7418888d305a20b4c6f589470146141c2818a3712960df435a93408147246c0ac854f01e22504a898079113e073c05181770f9a1d543d884ed1079246e1f483ef23ea246a41ec411082a1ecc7ed4755907a153c27484ef0ea93f7620a8fdd205613a4824502b882240aa824c7b31f5d40ae3d98fac9fbb1044209844320b53e268f984bf8b1a008c2bd873909b63f743528f8905a20b4c1be8415082637ac4a3921f128a104481584e9097e3b6490f894509d2006c00984110b423b1c8fb814b1f3a10fc0f1807aa05710542268fe98f663b727eec3131f133f747c48ed29fbb1044209905a9f13110c3d94f8383821de27b4c6b506a93cb60b083a4835b0dc484340c7818e104c7f440c7818e10440d68ead8882113c86741ad818e10fc0d6801b0af6160c009886900f516462208fdc818f031c2c8898f882a3ab22c8cf2d018e16447b48099113e12c42a0894a8147028c4c789432326246a7b4cf2d018e063c9ef84131ed20be47c14f699e5a031c0c98f68818f16440d68415018e1374271813d1f123cb62098f2c9f1306b40108013013a40ac03c82a90ac614d45c288e1131a26cc4d3926d135d3c8617d82f91f11031e2c881ad0042004c20a904909be4194790809d018e3da48568563205542b62c6857b0826105435295370552151c4538deb16f13da620990ac9e4316342bd85890826436c39a93070c3e3c847b490878556229a7b4c41107f226544c64b799ed22de2832c279082609ec798504989b63cdcaea902b835a008400984110826027403c94bf293d404e8f095a90d49401e0a084e29e23412417490929d5b043c26f498f814202a444f93b11285241e1be82d08b230b5c3d993de835b104475481ad2a26104c4c785911d5a241c7888fe984ea3cb2788c57b2a26160c2fa8ead07063c42483d007120e40ac11c823520ca3fa2803c9070486091411e9013219a3e624c7cead2a2606b44c783751e23544c7888413210d3c464838413047e3f8a4c7c90704ea263c8038f11219b15ec8c2832323e541962bd8415211e461419184e2a00f104c12290d89e73138c39c84de835b50ac2098fe32a2650ac756943b128206b4832900705c2241c121898f217209e479c5065aa2650aca1d8ead035a374c121823f046a263c84783452055263e2bd85830be617d4153898ea00f15ec2c18dd3048608d483290070be60a9c90941ad8b1a008c16881ad120e08d42c89006835b250420982e71f062504174841321ba256c4a082b525d60b84174858d0b4215ec20884db082e433441387bb287a26cc35286f7021e23840d695a9135550f62bd85830d264eb412182350b2217d48154ead88263ab2a1dc02d006639baa15c57b0026084a9fcc5a104114f9e3c8951aa7bf104c7f153d987b62a6a9dac7670e7d4ec62088413297d26660c884e289d713ac28b49958bda11824c7c6b5242656ea453c411131e229ca3d93b127ce2662453c98f132a12c445353b18822104c9da498f8822104c9d8898f275226649dac4b3297e229a9d8c49b0932229c5c28998a753104420991548a6f14dc68c51f5854a47d29d3cc3918654d161a6822ea5f30de44b352eb882610544bb8deb134d4b8eaa082432a914af60d8840e87bf077c1ef91cca3eb0a8c8fa529f8702465268cc413082a346294ac4b124eb126c4dc51f5854e47d2933c411082a499609584faa43f1acca2751f5a326263c4cc84a7114d469e3499480910b10444428460a32718ec20884130176124a8aac62f091543b605d90eca29f076c8a7511d85f63ec287dc7a7230e03a488e4fb98d6a0d5490f81309f3b0df496f4f6f83b64c827b4c3c105052de61418abb16f13adeaf0918723c538ee9788ffe9c6f38dc17d8c329c6f38dc7a982e51e8938de17182fd1f7138d639887270ef138b61e8922a9c5738841ac484990922a42710c5c50d7e4e1270bc37923f9384e0b494d49c1b2c440d38b2e9c0b))))) (q (q (q (ReplayFast.packedGroup 6 0xad44bb458982ea250c2bd8589113e187c39d88010e6a140c051875511e30b841728ee6913f104423081750c9a250a44dc3af0782246a3eac3e907de47d449744ef8c4a189c4dc9193125d05d6933817483231504470417582ea13bc0c889cb0f62273c3be83af0a8214d447389c30faa22cc0e78d8e8fab104c44d419182ea13bc4e783af0322271c2a0853511ce270c0ac926d233627244218b850faa4d244594191814605d42778415113e249c45381d9139e0ebc1598415128a361c4e188f10cea0b7c17584e326b2064440c88e70fa6548a478c9c3139e337c8f1835f12bd227e20a889f124e251244fc2b323c6257c15a83c712f513be209873b1e6105d60ba889f139d05d647888a702ea13bc47380a3056624fc389858d0af6251435283c31e0524fe08a837f065923c627788e702ea272c44f89cf014623c44e18535097d23c61e081d10f120acc478930506ba1b2c1b69433128a03c419648f182b20f040e892d8913f05d429f87b1938e227c4d8417589de239c0518a9b114e05d44e7853f097d05d61598175128a1ec48f1895e8f631e0c1e08413082a0ad41af897b260a37ac40c881313861f4c42e86f7120e0bac38c41758782105434d84e3065e03c41ae896325ae4c12051d26702ea028c47384ef8a8212fe4e384ef092e26d2051c0a302ea20f440088f1134626fc2c6857b097e27cc08781db23e6065435281bb02c205244de8984897f268c0518175107a20044788c51097e254408781db153606544538161076a24fa25fcc510b1a008c25f82d1021e076c7ce44bf8f6212fc17d84db1f11314608c89db8d3647ca4dfc58d0af61b0c28289e7021e076c0ca91f303760584352814912fe26f61bf83b5114d268e0518175107a20042a288f1882a23b428288f5153624cc45388f90d26138c08a88d30762236c38291ef095e23c24a1c4110826105486a84e9219124ce20a8a9b114e0efc46989278d363142441c37f232920f629f841324f2220a276d181114d05d60ba84ed0a0e028c2088413082a20043aa883d09d23ca2276c17524ce13b4457c9a3138e227e25887d9116513b6276853f139d13b6209871309da22cc44dcb8511071d4c79844ed91364ea424d89b482eb499c051841302ea13b44e5853f139e220c78e489b89662722441c3c30782251494f88a6897f12fc17c87b089db13b40ba80a30a7e3d9c4538a9b05560aa44f584b3118513b6051880082eb499c209841502ea13b44e389c303a637ac29c897b139e1be499d87810776203440380f110fa47cc33a871889db05d40518411082a13b4281854d0eaa20f42748ed905f60be479584db1d8d20f676e82fb05f23cd426d8ec88eab10543aa84e91fd11d5620887b31db113b6209841513a637ac29c897f13ce0eec4004175a4ce028c208841302b2220c0ba89e3138e26e48c9892f07de2a6c45381d10eaa4ea44ef878d080213b404f848c8eab0f041d989e712fe1a4c38291ef13be4ec425988ba82eb220c9338175136a13be208841309de52fc45944ef89764ea44e441758146499c0ac888319f6140c4df817509de249c4cf8755115e1f6603c95128eab12ec15389bc89df464c9d8889b09764ea44994175882a05d427783bd1ece1a4c27187550fb202c408a889e8fb31044209848c8eab04544a144ef8a06104420984ef013e12344cf8faf115d153620884151e3613a478f44ef8f1e0fa40e98159080213b62a68411082a206440881af0eaa13b4851417583a602844ed8175138212ec9d489ee82eb140c3c783e903a605642a684150d26138c0788fad077a13bc3ec87cf02e913be27684ef10793eb69c69596937f26fc9d884b11185276e1f492e713b533ee0e98411082647d44538fd9153624dc4df93b103ca0fbc7d680a11fb633ec2074fdb86ba0de4986896c9fb3229c54d89ca9f5f01e42314fad9536230a7b3c3c1077a27cc4a8869b022a0e0c19b49db903249fa441c51302e2499c0518547092e278c4e386931106246e54d88a6910720041d9897f0e0a47bc24c89de900310442098415214213a485540a3a4ce028a2f7c4150d4a138a051c0a305ae16342bd88010d8617bc8f987390d4917be40080a30826136c0c885ef11ce1414476853f03ce159c47c87530cf243822f7c0a309b620042f78883080a163416b802305a2246c3658f009237163416b802305a2413c7c4836312bd220e16b80230b1a49141bc83f923ea484c8fe45ef85ae064407883af114e0db43c481d107fe205440c87fd0fa617bc48389630a0a3d9c6c389da9003028c1d78413082a246c1ae880101e2064420288a711060df447a881d10321f4c9058907130a37ac4eb481d903a4c14a3589e313e61dec93d488385ae064420288a701e20d741d7888311ce0744ae0896388261054905890712ab25ec6f589c29107229c1d78413082a220c97988d703a20fec40c87d32416241c4aa8deb12c5220e45383af100a1ffc3e98811103a3d9c441890711f21e0c1fe4f67875e1ccc93d853911da274c483c1d102b205da400c91b06ba028c16b858d0af647cc39c86a5120e478c400840511070ebc4538d871386276c4b192f30ffe204440e930513a6150447448018146246c8f986750e720b5c2c6857b0d4a241c8f1835d075e0e144538f671106273c40092f29107337c7b288831112) (ReplayFast.packedGroup 6 0x70c24295ab01f211b4317879901760df405c8229070a0e0c1ae80b10ece1bc438387030e1e0f9c20986530b9618646e693e50a2613ac33a86e48a27225447588dd11b2234447b88d51a462392275c4eb13262794280c1d1255113ae27584ef89622292275c1d31bde105625888c48827004c32695d329be2a62208c013038602d405c814d178a05221ecc5a30c3d0f3e2ce841687931da43a042af8f3a0f6c44741ad8e0a0f4c8f740f384d64c7a063c7670e81028e1e48f2c813f1014a9e40238f6e49fa010c3cd057e0cb200dc3cf25e9004e06392670026105400d80a3004256a447684dd09be1d54079867501e2252c4f383c3013e277c01189d3035a1f4c4438f65210d06b60ac890702ee229c0e782af1175008e0518013004256a407989e7003623b43aa894b0786105426f80f109ba19d42c68023082637ac4bf82d323c6259c15a933b10161ff46b48361121d027e0518013004256a407989e70eaa252c3ea801b11da027c2a7858d0046104c20a84ef0efe06b46f5852b12fe0b4c37891e312ce1ab43ad41ad8146004c01095a901e6279c3bf84ef003623b43aa894b0786105426e86750faa027c2a789d302b21bdc8d7888710fa203c27587da804300844d88885014626c43ec88bb275249d2051c09f0036004c2c6857b0b0610542ad8505014626c447a84dd09be03c408a8a370d4a34644eb81ad075e0ef445381e50f2e103c155814122be54520d6d5230f9e204c0d6881d06d624520d6c7d11006229c0f291f5126e16340118915242605d44b6812906f20d4c1ec91cc82eb0d84a3840a38036004c20a80a309ba137c3aa80f3119619d407888d311f205d40d691f5114e233c9098385185a235c1b08217202906b6209841503b21eb41b5881519be1ff447483051bd60acc46d91e3056a235a0bac3af1265028e05183af11362a6c45383bd01e61d544a840a3813e140c0098415014603cc26e84df0cea03c40ba89b30146004c20a84dd0cea137c078817501e610440d6899513dd06b625d84a3118e4ec44e0417583a61e04a1940f38026469a051c0f301461e3c3c0878b114e1a4c15589ee81e7004ca4040a38eaa1a4c009841509be028c04f8503134e104423084630bda01e44ea84bb116d028e0788675082610546f592f70a5646f40a886f123c603cc3e687d3100e221c38c895113124bfc4b8409f8036004c209841511ce137426f867501e204544a28021138e074c04f8693139e1e041e19433138637ac4bd91bd101a478c15a895e813f1ec4010c4150026137c08a84dd0b1a15ec809401b931e004e0098021013e4ea4a4f4013a4ce027c0ba80130a0626bc25d88ab0822104c25194bf133d004e010809f0146006c2bd8583002610444d585f3035a01ec70741ad88220324707419189b61ba204fc02124ce05d405181910a02277c44284110826243c3ec88bb035a23b40e7846300c2129c4dc9193091a24bc909809f185a03044b391590f7906b627787d50a9e104c20a8193030606b454d8967114e1ab43c681d506ca0d0c40a881110061f6c97986f10566339c1d489d30dfa25fa280c191095e1f6425888be89db09e454d41918fb20084933817508224ea423085ed252a29c428288ba8043028c0c88b850042004c29b4191882214042a693d10a7e1d4c0c88453088643420c8c54d0a7e14cc4d789b30322144c276454d8a022212299c501110a14ca29bc541013914ce93381750a6a275c28389a68a2707443c692b48a0315040518021002654dc04e44bf87822efa0bac175114e12fc051802100260aa404e44bf8a82028c0c7819302ea229c4e38a9b097e26c41eb837f0f42052c4e48079097622ca25fc58d0af6063c2a285ee82eb05d425f41ad831e062c7ce417582ea251407c89cb0f120db40d6927d0a6e239ca7d89c2835b272c4e78f7f077e19e41b68789082610540e8949914ea05440ac86f10a66270a0bac175022a1d5429f853523e615044e589cf138619d4473878902b21bdc0e8850082eb271c3c781d90146104c20a81150eaa47cc4e586750d42273c484837102ea239c1e08a750df21bdc4aa4175813212c445940a3835a156c93380a30a0a22ba051d26702ea06b42ad80a30a2616244d8811523e60c8c0a58079118620042a688f5113f076c0ca883d83760522400c8a7055612ec4f5454d8b12499c4e58513022a47cc35089f302ea0f042a645898eaa144ea1580a2835b20f493389c7014609dc4a1417584e6028e2898175128620f40518413082a06b4271810f022a252c2c4873b0ea6151c6f58d8712fe07943d09161056a4be22c4c83d0a2610540d684e302ea04544a580a311e220020d6c5890a2605d44a1883d0e6a250c3a98675113e1a6c4f1890f035a421c4f3877d11c2200438f83e11112251c47648e193ce0ebc1e089bf11d9227e2c68411132a4c1a2c4c51302ea20f427380a30566104c20a89b123c6259c2c4875512960ad44bf8deb0a8e076c0878e2c8eab105449345898a2620f40ba84e71362250c20a87350e761cc42a284e310024e244768115114e0ef44a5451382ea250c41e84e701461054281858913621d5428987350e761cc42718801271204544c6451391c2074c15991e312b626cc2a387811136144c9759431056a03c44ed89408eab0acc8f1895b03b6314408789411c5a)) (q (ReplayFast.packedGroup 6 0x1f3c40c88110fa6201c0b9892b0826247c1f3933b01f603c4175875482e71d6c49081d10f9e204c42e8819101e1f4c40a880303d20f040fc81590dee3d948df81770a2e24d417584bd185a578448e92f31251000649c875b1242029c46683c103a2008c0fe81f70e2e398c40c87d300020cd407880fb123e104c483892a81f71d6c9058920800324e43ad8921014e23340e887171cc6205c42f8811100e20643e9881510e20b5c1e0802312621e340f681f9079a247c0ab933b25561eb41ba838311f621dc48e89350baa0adc15c86ab0da219dc2fe80010c4608746bc83ea80031f2c3eb87c70fe6094400080fb02e517f62fe86448e2f008c0fe81f706ba1dfa053c02303fa07dc053835d03d253ac48c41e98eb607a449040a7926224e43ad89210e92247c1da8ce50e92247c37c875b12420ed43c692a480471d6c49080a71272008c1e083b5119a1d2448f40239262029c3e889390cea1d6c490878d004623343a483e1123e1be438b8889103633940fe81f706ba04641964023814e24e433a875b1242008c49587d51ec9008e3ad89211262029c49c86750f1a104c48f86f900451f56444881b24fd1f4649c86750eb624842c781fd0afa07e448c86a5077e12bc496879b24a223340e887cf1022204c403885d1eca24ac2098535123e159499d82b5036633ac48e47cf8eb624841df81fd03f221ec1ae835f23fa24723a4c1fd03f60f4479641e986d623ea053c6750eb62484498878d03d21f3c46681d10e920f4c1f187390e5e247c48c8565125a12d449188fb06d6309c40a88710d2624d42ea84a3014e1b4449289290d4e49323a4c7cf12621d6c49081fd03f6480c3a487d08f9f1f3c3e8c75b05611f3e1f287cf03ee162c0fd8099050a1cd40cd90ff215d1f3e3ad892103fa07ec1d792030f9e247a0f4c93103d21f4449647cf87621f3a3e8c1e3097622620f4c75b03d20ac23e7c6a112311ec608c83348f5b07f40fb877f822a0cca3adc2a90556226449884bb230224b23aac1fd03ee30cc7eb4753a04e3f5c11a8ea6882705b420947498f1a0a94466871faa4a247a38ec63505411c6638f87490e391c2e3b3875f078a4af41d447078c76525237ec0130d261d9c43c8ae08d2f063c2f7c085251915363188adc8a2700c462584168243004c05c80b5039215643cc862f0242144c2c795cb2b8e482427145138242144c2a6458d8f061edc1fe454d802603e43178799016202e405a81b5037a1634329827d04f6065490481410b0a11ac21d854c8b1b004c31780b1017207242ac86db231217b42f085e70876122c305801f2ba6389c2a6c54d0b131134754454d915212c44d44513824202c40e192b90a2656648e445138026070cad5842f090a1e642ac81c90c5e1acc3bc92b9024202c405c80b5036a144c90495d3269e180cac780351e61144e00992930ca5048600981b5016a02c4090857b0c5e070c2ac879903925784ae595ab085e12141be8383033e1acc3bc81bd1e6216242a6851325251626798864d02e915ee04e928d006a4d3a2a6cf3104da185413d83a50e2114de2a393ca8a6709a41d6452d806a0a120b3c0130e121c34ae9412181f2059c3178799017202d40e48559024205d436d85ed0bc2223421d89a489d72404451806312e905d630d8652824303e40b3862f017202d40e48559024246242f685e10876122c305847a8243004c07c81670c5e1e640de86530c32185413d826d02ea1d9cadf83ab024105d6009862f016a1e6432980b10c2a11ec245826d04f618641be83830392070c0da81bd0ab21de40ba8709074a07f41688bb10b26003c212958f028d05d63bc87112b8e1b920b3c01302ea144c27585330ece1c2c38395d307060df438782cf017602d413286f10c5e1e6405c8229070a0d7405881c3036a06f437281670a3a4c2c0d58697028e03bc2e5925d004a109401a852d050614dc50284ad159514de29b81d92552153229bc4b113f914b633a83e70a5614b42bd853710e636f42c1c3bb170d15ee6f7854d895212c453345378a6e2eac5818bad0a0655aa29bd01d0a9a085c29b454d8962287a296c52b07ce51d42968b1b175e55a45ab452d87f64aa440a8c6917ea2f2c5d188032911059e1f380b1016a070c0da81bd0a5a13640a38d6f02ce53f4142416780260f9c31780bb017208a405a92930b96059c2128025006a1534a3a90ae8a9f1134aba454d87ce3cdc8578b791de6532c5a882171756140c5d6453789622842299c01302ea144c275862f0f3202e405a81c9038606d40de85590a621de42b38c5b004a4c2c61781471bf6122a295c1d303a2073c52944eb837a13aa289c175037a20e4209812109d71c0c29c8530882707f40fd870f075904861c2838306fa02c4090889511ba236446888f711aa567c472412181620e1420980bb01720482209c1d1039e2292090d4df070a4f941c183e70b1e07dc2c5837d045204842588eed1dae104c791823701f22432090c8a1114a227446288a3024222c20bac0130c5e1e6405d837d070a0e0c1ae80b10392070c2ac846d090a03e4ad584eb23121de432986b10d5e1b6430c861b04fa09ec13b826d0b2638449f285130a5605d425888c50df2228a295c4b1112d144e0fe8f03129105d6277878f22a62054409880310ba1c6c49c894f12de05d44e644eb8026) (q (ReplayFast.packedGroup 6 0x15cc475890d02ae0744119823707f620444038501072627743a892628ae707ec00082870a020ac42a1880b1d16032477e4543895e2442280c1fb0012186c81e44eb83fa07ec004920312fa07f40fd8009240614044b98001050e0ac40fe81fb0012480c48080011146028446c81d303ee1e4c30d84a512f218bc275828d042e254c2a188190f820304405823504720ef47d183751279150e0fe81f922a62cf41ae8f69130513ae4808001114602843fb87f50f8220440608b3d09d657144c1450183fa07ec0049203082b0ab40adc4af1301054e1d8835f182903d60a9897c813f058c29d92688047008c76b40098a86002407a815b013e4f9420a8001050e4524158441583ee15f42c581fb01320ab420a415b8fae07dc2be858b03f60ab428082ad0faa23220aac2ad0afa161442140f58a8605540ad80f513ca0ed44be40f582b615cc15687d9076a03d22b9c09f00020a1c158809f27ca07dc2be858b03f6140604c84158c3e0a12100c74912dd056e04f93e503ee15f42c581fb1326080414284ef055a187a0aac0090a86027c0aa88dd12e6264c04f899b0f021be44818001050e07dc0fc81fb04020a149a58887101e056c4c881630a7640847e8819b046e0ac432690bc8403026427741558012055447b89e50402076448b800103ee07ec14287d913da189c0fb857d03f227b49bf9263203a08dc7e54201813210520aac7830402204c42e8154860f058c147c1db2b25086e1b5810d0e2d08060fe81f907fa497c1ae87ad121905563c180090a86055438d41e9895e23ba0a9c15311b105560fb81fb0df225f446c8153050a07643c1886f09620ab40f44153813203d625888a28013150c04f800103da05c49f287cb10be06a40ab815502a625cc480927f102a20443fe87f50a021d4437a86f305220a3c10b821b0432094c4a987f10fde1c7c3a480090ae60d7449e82010cf603d4183485f813e150c0b893e50f96217c4318819110e49fc4b989930df21e0438d48638fa6027c2a1817127ca1f2c42f886326ba264a431c7d310364d744be485f8f96027c2a1817127ca49e43ea8903103624023eac1f70afa07e42c281fb0faa21bc14280c92a7a210ea9b85f090731934142481ba4fe204c42e87831c011f2e04f854302e24f944c38157013e266c3e589e510031e3c69647d9855a10523e5c7d7055a055c04f87cb13351f5e000809f050e1f3e93c82b08f9727b43c68d2c8a87027c0fe81fb08260e9c1d285430de205440d881610f96266c48b896f13b223dc1b281d10a32210c40d91532a4227942b389ec8f97000404f81fd03f60e940b087cb0f9e150c3eb8217082620043ec81f91ddd200613e841303f240a43ecc0130b1e15f42c58585003d1f5e4ab83c111a91f3e48183c111911f2e04f80010fae1f2c10b87ce8faf07f40fd83a502c2150c209895712c22efc46a47cf83fa07ec1d281610826240c4858bbf11911f2e00981f90826163c2be858b0b0a007c80e409f8552027a3aac2b52009150e0fe81f903f60e9c1d287672841028e0d9840e813f1f643e782ab013e231425d89ec813f20043aa82ab0fae15f42c287cb03fa07ec04f8543129a0ee41e18981014623ba3ebc8010eaa1f643e784bb1072027c2a187d690730aac2be85850f95200615587d90f9e1fce44b84bb12211d5615587d90f9e163c0fe81f70afa2a6c2a1880d10ee1a944008917122623f433c87f321ea05043aa48018afa163c35281fd03ee207487a8801028227c4ad089ec903b207444e4801800207f40fb81f921ea050471b94650cf230e4400896a903b12ec4a6480d83fa07e470b480b83ee07e40fd8ffb046a3e92400c2171f2d1f663d182ab0fb11fce0fe81fb07720f0c48080a311911f6690c87d48faf07f40fd889d07720f0c45180a311291f560fb857d0b1607ec30f87d1a9be0a123e7c9e50f9e1f442a189488fa307f40fd83b9078625f405188ea8f9f24340fc82ab13ba1f1c54d89e110ee175481147cb953617c23e3c90d000207f40fc82171c2e25923d8c1e523991eb61b291fd12c91dfe84a952c8eb708e47cc474fa3fa23fa04fc1f703f2027c732454383fa07dc49f438183fa07dc1c085428e930dd438fc1fd03f247f238bc8fd06ca24ea33bc12b2b55191634986ea871f3d4416e8fb6867f09eca9e433d871e0cf419f91da8c471e64ae241e99c0238240f445fd892e27722a1c69b065d145e47583b312f90ffe45288a30766225215cd019213608dc7e24177aa3a218c67240fb83aa5482000c001054e0a9407d81771179094697195431c8d08767758ed5046a39320f4c8b50826228a0bbc499096622b207dc0bb0c761d3a011c2371e450006011892d24f20002011c023119a1d6c490878f01f624e4053871e81f71d6c490878f004623341e080fb123e104c5df892a81f71d6c49080232a4a2332011c001055a22648a484b1125900060fe81f71262008c00080a7123e03ec46683e502ee1ec448c41778eb624841d881770a8612bc496417783fa07dc0b9d0c11fa20ba482940fb8002029c48f80230eb62484498878d03fa07dc0e880fb07660f8c19a832f01e20d741ff88190fa6482a07dc001014e247c0ab875b12420744498878d12320ef40f492d907fd029e0fe81fb07a6480a000c0230eb6248449c80a7119a07441e080011232) (ReplayFast.packedGroup 6 0x27122fec99d2ae626a22b9c0190b0a01e4935843d08d1145e0048551080a152c0008217070e15cc156896901f2259425a851724d625622b9c0090aa210140008217070e228425880f912c9154638f85510ae649e4000828700120ac4204923a8ae7000410b8965096222822a8c001042e1c7c2a5857d0b0a0ab44b4855102aa21a42add26b0a2d15460fb81f91cca01e425589588a9709e400445438ebe446a29ec1f903f607dc7c88e791ccd145e4b2895d094625a2280c4471ab208ec69b44c59dd608dc78a4431837e3e0a0adc57902b510561fc8b7887ff0ebc71b43df8eee1dd21ebc55719490e4e3819502871b00cc9fc4381817210c219ec5a114f50b061bc8c5e856b049c8e54291825a0b02145c6331909086e070855083d3004c14380012429066e2ad8bf882ef0eeca18415b8b0252a208ed56521dd03d61d88ac68013004c07a8009023a163c2c2857d0b161e4c30d915d003e056c85840f583d2047407a809902b607e4776811d01ea02640ad81f71dae047407a80990436066c0ad8233046e05dc14588771e4505de000895712d2189c0bb428b823a00240fe81f90d6a0d6c2a291008437000407a815b023a07e404c956903d3086c488419b855203d60f48009023a0a2c1ef80f502b600040fe81f912220dfc4a68291033625a2148c80d051507a625980f5023a002414583df02b600040fe81f9112e0dfc406889d1142066e10b875481eb03d40fd81fd0012480c15a811d03fa07ec0049203055a49f419e415b82b6066c00481fb023a0ab415481fd240649f40f4833d07620a4426280b128f217f44dd40b1816220ba19ec981095e25f2148c94d095e25220cdc013001204742c7857d0b16161487f801f0a7a066a10dc11d067a00220adc3d702b6047400484b10521056e1eb838d001204740ad84b124fa264a0adc39303fa07e41d8815b06ba47f41ae811d03fa07dc38b821b0659056e0ad84b107ad056e009839307620f5c0ea8001014200240ad8793023a163c2be858b0b0a10541c082170c36457400f83ff129214040608061093626dc0ed810d0c5e4a1c417450183aa1ef43df87f5102e222c3a58342870304741c08008882b0e4c1d883ff0e9225221ffc11d24fa00221ebc013071a0e4c004815b0f260474000858f0afa162c2c288a50762227430d915d003e225c1eb82170e9222821ebc1fd03f20f5c1c5900a87af07e40fd8ffc8727056c07ac11d02e207f40fd8009240607dc30d828524fa03d21c6c2ab02b7056c0fe81fb0012480c15ac8a3096626020adc009023a0a2c3cb83d70012047414583df02b60e3448882b5101a25a215ac00103fa07dc0fc8585056a085c7c982fb05f240347ab915f2012090c0a08e7a871b0a2c004811d07be056c00081fd03ee07e42c284b3112e203445082b5042e3e4c17d900d22be40242ea8a9b11810e0693e8964867b12bc148d27d1219056e44e84b3129904760008287023a0ffc0ad82b0823b0024929811c8517000414382b082b70024957811d83fa07ec0049203023a056c145897d0c3e23aa145c15b055204740fe81fb0012480c14584bb114622541db91c511390a2e0ad83ff023a07f40fd80092406260447783b70521056e1ff815b03d3265c257899282b707f40fd80092406047428b83ff03d20ecc0ad41e983fa07ec0049203023a145c1ff81e8823b07f40fd8009240604741c9828b12a6235419e89570f1e549219ec2a90556228425d896885170e4c0fe81fb0012480c145833d070225cc15482ab0a010e060fe81fb0012480c0008381042e24021c0c1fd03f60024901815b03fa07ec004920300020ab445180a105190cf60fe81fb0012480c00081f70c4e260430d82ad0fa10a468e2894c851707e4145902503f209f4776428da4be45c4148428b851a0e4c20a828b0002085c004833d0c36150a19ec1fd20ad0a2e000821705120a2c2a583ef071a0ad419e878f07020aac481441583b2075c0e988dd055222521c0c78f0f0e1e2c4cb89e9070225321c9c11d12ca00041c981f904fa243410b9024872700040fc8eed042e243208ec80d023a264c475839311720ab44ee878d03fa07ec00492032a4a25f21c9c11d03f600240fb80bf29be0a1430d84b313b9047608e84b10726055c20a439383fa07ec0049203072504764068001023a02842b988a5055a555a2b9c001023a02844008415912a0ab40f4411d823a07f40fd8009240612c41c9c41511450476406800900020a1c0fb81fb0ae604741c982b0823b152c40681fd03f200041f781f7055a555c0ec925f103206bc08e835b0d6a21dca9e952f00f254c22b9c9030f1e549446444eb8fe62432146c28d05560a34275890d12220aa425d889689d70a340fe81fb0012480c275897d11d615cc30fc3b7238a25222b9c1f903f61f1c7fd44eb851a07f40fd800924060aa42758501930212ec45144eb801200040fe81f903f62a6c8e2880d10ee20742758217056a3fe2275c1fb12d613ac4b485d5207513ae46a83b712750a3614689932aae0ffe15681f703f600241c9c61b0fa10a3627581fd03f60024901800107260ec41d988d111d623242b98793055a186c1ff80a1094a238c31784b711be57144798b3d10221fd414682170a0115ce2758393076607a447545018e9223521c9c4eb03ee07e40fd8ffb1f4a)))) (q (q (ReplayFast.packedGroup 6 0x1dc40e3821506b223cc473848309ae0b5c0dc8a690d9e23d417a8e1f1b4e0384168814d0b0238542298dc50a1637ca47aca690d9e120c26b835d0ee2071c10a83590372353469a80e105a205342c08e1508a637146a1850b8a1646e2479c4db090523c671982f51aa123be90d822e91db09d467e48eb85d64892474c5570ab22392473c2df05b6359a472c5bd08791ebe27488c70f5e4dba471c1b9038e0522470c64d0bed237e0e381b9029923164628ddd05c2369a299c53307cd237665b82e91931236e2df85f291b3315c9de48d7917a11f246ad18f0331234e2ab8559026523462208de48893117422486291959233e0188c64919b0a8415848cb995a324c65488c789d244f2462c2e905f6363245ac5550aae01a489c88b51a35230e2848505186122fe13c8cc28cb7196c32e88bf1a9923062ab85551b2644e46fa48bfa2fa34d245ec01d09a520de2e985d715291c2e3858ad08c534f0c6f244f184d20a82146c83709e102a60548629051922ee6cb84e91b2122e667e82e9199522de6ea8d5105f638ca45ace1f05fe3532034c0691a5e340c1748d0a80d301a46d382e71acd22ce1ac835b06ea0b4a458c8a90dd114066e18500915f111c6ec82371a751c2ea648abc81470dcc385948506ae1d7405148578c9e215a456d4c305fe52ea455c08b028655c2239c11508e522a634c868906ed229ea0192fa914b1fb43fc8c8e912f02d405c85fc91130b5416883131c211ade16a82d106123842354c6b7025e13ea2dbc5a50dc24f1a053c011112e029c47e800907c20f8c1ea83cd1192245c481890124fe20643e9889a89d71aa428393fe814f13ac053835d00220aac444835f0b6d029e00884eb014e225c25891491219104e76a8f1905d23c02053c01109d600241d782ab1112225c46481d507f6206445289010826029c48584bf122d22963e980111192055c00483af2691228e17f8f608e9f1acc37445b783fa07e43a7441f8b6e107a450c1db24d2043c41e44eb8022000414382b1230213aa44ec1b52235226e0e78aae9133131c27d489580222432448c1e7028d222e00888fc9113004448148878722051a442c4cf020e137a43cc05b265d21ce2f585e506ed21c60b6870f079a517a434c7bd032d218e92d91c890bf4e4423d860b0e85210e0ed91df032920fe7eb82eb1f5520a605c8024903b088c956481786ea4b7a183c53b060d20360ac9243107e4c12405d403221e5742400c4a728211ade27c92fb0d6e0b423fbc2a72739107e414841e8fe7114475947f18b0a16fc2de805f00491fbe2f381670f8a05ba1cdc39b07cd1f66381873e8faf1dbc3b086e68fab14d42b281b326111f461f2819c8d231704ad344d189a2199c077401380261a423e7c01329e51f2e0098c488f8f004c5e241ab802606aa3abc0130ead14be009852e803f004c00f47c5802637323dfc01319b91d6600987588abb004c2ae41178026045a3dec01325951eb600988788f17004cabc4787802656fa3c0c013252d1dd600995808eab004cae9475180264a4a3a5c0132a4d1d2600995068d1b004c346474780264b4238dc0131aad1c6600991628e2f004c44846f580264f5a36ac013279919ee0098bd48cdb004c99e462780264cfa30fc013241117f6009930a8b27004c8dd457380264b4a2adc0131751154600991308a97004c8ff453d8026456a28bc0130e8d13be009918c87df004c8b443eb8026442a1c8c01322110096009802486ef004c2c94289a5461c62127d5af1dcd0866336851d09a50806009911f0c1a06aa0f6c02f0f8906be37c858c82eb0b9c7aa412384823bd206cc79302e90046004827904f600440fc8ef68023002427783cd0002085c277801100120f8c100401180220aac00484ef00020f8410b874912ae235440d895280230044277854b0002086410b828700120f8c1f083d5079a0ac4091831d070621dc3a4807912ae25bc46a895312d214f43c181d124fe055c3138289049e206406c88108247000414384ef00120f5415880110a96085c2be8585024617c40aa83770ab5048e000828709de00241ea82b1002207dc0fc80791cc9004628b801081b31be400483af100e0e443a4800107de07dc0f681f91cca39141c1807112d60fac0d786a901b2048a28bc27b00110046277854b0002085c2be8585002217cc3a4895912d2175c79f401189de15f42c280110a2e17d41bb82ad0aa10dde0fe81f906ee3da22a8c001042e256425688a08023006400882ad00f5145e0fb81f91f2913be0048001050e154420284ef0f9e13bc28b81f903fa04a41ad875f24c113be0048551080a17f44c984ef055a265c0fc81fd0a2e318c2a58c2d10ee12d42b9898a89df00242a884050bfa13bc4c945fd8a2e00242a8840506ba09ec1d78001050e17f4158861f1172497c3c7881510e207e40fe8c63116204a4616835b11821a9c3af876f0a0a51dc329461f801210140008287056209ec258861e8c4718bc311461f80120ebc1ae81d507f6204440388190fa62054438894903f207f40048129185a0d6c4f086a70ebe1dbc3c486530b9a1b4433a867913ca029c1f2839311d625f44e88dff241517f628b81f903fa04a41ad876f0d4e0ab4616887718c615441ae80090a960ebc00c85850ae610ec6808c2b0f120ff440a88710bfa176436a85070a12) (q (ReplayFast.packedGroup 6 0x353426b8d028a071b0c22d85030dc2196a281c45b03821d8c3b886e50906135453480470a06353428585992469196e0e08047005a1ebc6b3865b23a51ebe22d85528ed7141451b4553808e1eca286c02b046a4d1a281c04714d20124105c76b0415112e21f87b2888b167447541c18382237a20ec37115dd070646c8e1c814b4a0415391fa80d344e42714047838209cc22585530f5e111442c844100d2011c6b38d4d192216740168417103e209c41187a90f7620ec46388b8808f16840198441082e208c41d881f0f52070428182d7008e32a446591b9068a1b0c9cd40478b4200cc20b88231076209c3dd81c1008e1ee403380a523722682052c1c10a060b5c361841d014a35ca20ec8231076207c3d484e90a1a1072034c55310b2110420c844b0f5e11140348da71a6a237445d802b008e4f8c40f882710461ea43dd883b11691436252850c90b3154c2258859116e22fe21f845314d2234c22a8ca290d700ac11a886a916f22dc64487b9198d22de13c81c090b322fc0e0444b8aa635442258d1f195a216496d8de50f7210fc22b88d314d11ee601587b926352166656802b00d2366c28185550ab2110498d88270f764eb445b82431aea29a41a28d9d176200542c38df88aa71ebc22284e30282140a225c4451c660bfc6a844458382111445f8273038111162258a69088a154c22988588f7345ec45b476ba27622da314cd070bbd11162258a690aa610fc22284530c51154e225804914d2120611b8dd28897142c01781c109061ce428184d500d20b5c2ac86e10b4a16dc3528d971b364f5432a85a10ed6357c6d188bb087e1ee20e0c4830382154c24082f9089512060e08481009229a42a982371baa20b62298dd28aa7154c2b4c5550ab2358c71c8d468903154c24085691aa1120647481c10906140c16b855311c612042db87350ab220b46af87af1ac600bc17c8dd11b96110c46385a1194123a6281882d0aa6238c24088e71afe34c2471c1c10906136c2ac882d1abe140c2a987af00d2340c68f8d151a36342c22180330b42105c40f87a9118e239c682482d83821dae24184db1c3915a60e0848309b6375417c8d1e84ff11546e941c184fe154c6b38ddd0ad238cc0348da7105a140c2ac803311ee070465b8d5f1be6110c98d881f0f52231c4738d80838309fc2a98d671bba15a417c8d2f00d2369c28182d70ed6070411a88e31b0115a617c8e331a5e140c5348141196e11541218dd284ff09fc6ea827f0aa634f417f8d110a0605042b448e780a236722b4c27f0aa634f417f8d110ad2327c22a93e3104e1eec2a98d3d00d2363428182d70ed6070445b88e31ad922de0158045046a01aa2b4c5531a7a0bfc688850314d215a40a08dd5193e1b1c9f18b9d26ed09fe2a982fb116e09fc6b148b78aa60bec17e8d0300d234d42818d5111d2207c3d488e71a6216fc1a291d7116d23a628193e302823242473c55305f635444168559116e357c6a18443118d22de17d8553105a1ebc46288b691c70d148e38de125f9231664893e3104620ec41387bb103e1ea422a802d038e472445c8045118e019c6a18cc3017e4e3c47448b99b5a23ec02388b5883a4f24286482d8aa61ebc6a68e1f05f637423d7c483097a135426b88b48aa71ebc03485531b4e16b403482d7042600f466545538ed6070413383ab0f5e23b416b85ad0aa51ebe9de82d70b4e084c01e87af05fa334a3d7c2d70b4e140c109803d11b232f2281c50305ae238c6e387af1b560bec17e8d391a1a48bc9de47af8a064f122a9d36b0f4d01a6281806905ca0b8c170850b1a5e359c46293bc8a17120c225c4db1a5501a615985030a160bac0348dab090237740788d6f1c3901a6034850a8327112c3d7406984e60b9c07882b300d2330c24187390aa615540c985468a170acc2858d2b0a0622e441682731a7120b641688b904f2315c66148c59b8e315c6b348b985d2120c26d827919f920b624184db056620b413c88b8905b4ef445f450b8a0636ac688850b118a236469e450b91e63442281c503105a460c139850b05ba0b64688450b85ae140c28585a70426003c41682730ed6070413383ab0f4e460c6c682ef1a1520b628182d70a1620b417b82f1245e4eda416c5030a160b5c9178d2f05de4eca285d3bd0a070d740e381b9029223cc285836f06c20d740e387630aa6155c3b885550ab223e407886e9021e24041d78503105a31346308c6717862b8c1ac9523042a1f343fa924b05462d8a416c8f905ae0d74285836f090623c426b88e7120e353447d882d11e9241e17a82331c3e13a493b450386ba142c1b5836f0ee21d8c37488f10aa6155c2ac8c17181e30742818c051c62129452b49018ee20d743b1848311f21ba447884d70a160dbc1b581c70aae06e42078b0b182e0d6410a88fb05ea0bb46ee48fb9a9a13a46d6450b91f623e424189011ace142c6d684d71a9a0d743b185570ee223c437484e90d962ce2480c8fb0a160bd493b88f10886374a47dc35d11c7071c0dc88f30291142e285835d11c523e647c8d6705ee340a47cc2f305ea34ba285c35d0ee223cc3b188f10dd20d743b881c7042a0d6447988e705ae142c47c8d671a6a0bc497e88fb1a7920b60e381b90ab205346af8d430886231c41691b891f70f1c58548f985ea23de6e9843f0886234c6f9450b86ba) (ReplayFast.packedGroup 6 0x8642714b578b761b025a8c7930e7d2cf641795d0967326fc9474b33838606d40a44b31a232051a58dc61106ed2c0e26584fa899b13342a34af18e1a1c244394ae3917e457a563d201266d2a6601d814a8b4316742d08ff6938b0eb438489c494f7169446986a494eb234c46c84e294d31dbc3b086e894af16f4ae74a1f87e6154c4e4c56913911efe30887be8213042401247f3889a1fca4f8c76713e127ce3c386e493e318444df49ef8e1e5012220c44f08823f7a47dc79d11f527b6469930693d718ac0d5939293d3011c21e49e7808e10ea4f2c91b0451278e0ee819693c3277c1d683490aa5277e3b3839706b51cce394873293bb26fc2a949db8ece0e5c1ab49d99f8e3ea41758f4693af17f40a3484999ae2c645978849165126d67e289b51ee52756759845721c9274e62d802493a30dd494749cf8ef208ba4e6c34d0aa51aa60cf86a89397180c4e4c70906ed250e60986bb06ed1ed670d84531b72250ca228fec80d71ed403549c797be2ecc61f81a718792716386837693874cc469449c19a123cc2399c7330aa526fe35e86b906ed26f6143800107ee098c1cc8391039526de25789b693770a1c00086390c6a06ac8db49b98c16154a4dbc4b114fd26d6173904c93671b6436f85529363154c1d688b90d8126be45c8bb09357021c05e49a5934a26ac86286cb217126ae36486cf217526a60ed8194934f1e1c37349a5a0fe41ec36390769347444c79849a180121e4c3ba873e933f171c9a2499d842a111c45c835111e60dda4cdc7910e7d1276953849d14a1265e0de81b5033126563b3875d0dcd264e22784511ce5062e0c58183039526461628024931f0bcc9bc498d83b620d24c5d07f05fe3dc24c4c68f066d261e1658376930b1e1c27749838e56234a4c0cfd308ae39b24bfc143027623724bec1430276072a4bdc345273125e625b8b8092ef0bdc7eb42318ef208c24bacde90dd616a43c349738f7a072a4b8c0e10049032e06580c3039508160ac86f7040925be0de81c301dd11f63e2847c92db0e44897496b811a072a4b4c2f305ee3fb24b3c2d705a107d60fa8a3692cb06ac0e04963811a02244604961a9fe28ca4afc395073a0a124aec2ff2175256e45c82d092b3450c61685bb0be9255e3b287730dd11fbe00b8019002a17843f749419282255c24f8df692af25045ca84b517252556325946e88fb182c23e495385560e1a4a8c1150661253ea1a8342929b284c2528b22929712945ad494997f6293a4a3c7c50a610e8e1d182648a0f1c0c0b7416787e6059c2a941f583ea14242838b96928b03140e549439b720bfc173906892832e3c5c484a3171924f60738024927705a449cc165004924de37486af05a124d6a4684a1096e2cc2493c03b026e04f446e8927013a05fc42c4933811a11ea498c5a326fd24be0da929a925b0fd409481ca9257040c08881e8815f078c05781ca907f4e9c41f8f4892533404ac743c5878a24a45098b291a023812494c4b5093e285c6808b30878b2cac5a18a19093a340459940a3857e0f140514927814e237401d861f01392496a9d814c9247079c490c12b0291247e2c9891d83d20a8248dc05900aa072a48ccd950509245607686711969244e99b812d09a5243e2d093d2908321048cc83ce9213376c1748d8a920f022c0e5490185fe1eca47dc6b30dd923e60b481ca88731dbc2e280b1087121e65858af1146e0d9c57a4047808e21e2348c0470d2122ae02388aa90af011c42b4201808e080247bc04719fd23d60238dd691e7011c6f148f1808e3dba476c0471c6923ae0238c08834b011c0d248e9808e57aa471c0471b41237e02395a491bb011ca4948d9808e572a469c0472b8d2346023924e9197011caa948c5808e575a460c047225122fe02393dc9177011c8ce46ef808e1bba45cc047256d22de023932081cf011c073455b808e156a45ac04725912236023925690b3011c9104853808e22323bcc04723a91d8e02391408a2f011c28b4669808e4622277c04709dd197e023911e8ad3011c8a64559808e445a2abc0472229155602388528aa7011c3bc41cb808e072a241c0472b964fda0e0c7870dd106e60238879087103f62c0866900934a141ad40478372011c24181c10aaa168401980fd09ae154c534844f0cbe320c98d80490482208c42881411b62371c9be93aa8aa706e42ac8d5f0aa611042268de48aa7154c2aa40fd81fa34aa2aac2750ad107062aa855919ee38e466c40fd83822164705876301ae155c01880470906381c66c82811c5215a40b880fd26351d8e42c848303821d8c26a8df490b34bbc0e088c10aae11120e0ce3d038233da3b1c5550ab2390c71c8e0a8aaf06e42ab8559087e11042268e251bc9197e02382371905142e02892808a070ab4878445b855a28aa224c5810af217ca0facb8d0a0a2e2a0e0c5550ab245d20dcc1b9038235440fa87e3008e36ca0fac1c11aa232b40fa802b104a4c6a0fac43f03ea112453441f5887e234c46841b9837207d422188be83eb07042a98c90838f197c0fa41b988b6140c0e080470906071c0dc814709b61ecc6b3450391be116c28180470ec628dc3638a69038e06e40a385530906135c07881c1118a142a3ddc5bd08c51d8e08a87628f5f118c2de85f08ee30a4c1424763a8ae120c26b8e1c8cb715e42f8450b8906))) (q (ReplayFast.packedGroup 6 0x172a6dccb051c1a2cb24f1c1630a76278a314c59b0c5136c647989b89b5b181c23a4cf189c613945f8851b19e136aea608667161703a40728b0b059d369e51b8da715ee17545c74da78bb256726d0c51f09a5366e303847a9b2f320439a8d529b27139429f8bff1a9934062d1947d2ade34026c8c039245a49742d686ea99231e5c64849b98d262cda303c6071371363e5058aff09762bf25cacd53166d28b65ca84b3093228b25caca3509362e526c6ce19096212bc50c4cc59a8633147e94d87a82a577451684a3146507760ee8e2c9b032e7c24b8b949aff38949c28637016135f646289ce9af30384a874d75891a122c43381b503865412266c4cd09c534ce2ba8d329a731b7c69c4d7388a6110c8414d718c3a269a4eec7910e81274e1fa89dc8a63151c3ac85310122274a689c39d1a260b526a8c25b1aa11af635e92849adb15fc2bb85f28dcb1d9c3ae86e49ad31dbc3b486730e35196e2c0865a9acf2d6c3344d6389c61394269853907b1357e1e08bd095d707ec076938104ba009241bc83715d617645494d598976129c5f3480195b2281c2528ae6886b504c6be9413100210d26abc71b09213546112837697ff161c5ff4d4d89ca138c29a84d29573175455c4d439a860be41708f6a9a8741541738f789a7b34f47f28d430f6534f62cc8d3c9a8f40dc1738f5c9a873f9482f82e71f0934f693984169a731b6447981aa9a6b138c19a80ed0d6e134a698c1b30329059e3cc8166916704a44594411836a10422aec0090ab9330e3af8cc2908300c442040fd8ce203f2444c6671111221629d888482b7161c0ad48b1807e4ee2384c709116132f63378cbc83a7074c8c8441b8cce106a057c3f7015d16de18785b682ab05540534c278cde309a697c45f26511de610a87789a57171c2a9485590aa3b6a694c60517e1348e0e98dee885310a497d48cb8d7e502a300c60111951d1e0fe8746972f443ca014987a25a0894a26465d85f20bec7ba447f804a107e0b2898683e7076c8f8896c809705c423f8b6b172e07cc6918f5b1eda3e3c7c0865d0b3a012c20f4d23a3ee000c2b6859d0f8622948374d1fa702097ca264b1b855a029c58d4d1da702138a455c0871155346e043808b118134661ba91429a0b138c272853b09a52ba65748d05077e0f045514d1585f60b947d94d118012187c4d44ac7958e17d2686d4b515892a7664f8a9d06de2b12685c47508ee15fc683c01522cd34165c083c315812ba65748c1f077a2e8a681c5470a3e138a3c0d45d0f012d1e1e991871e71261e0048987075523fe07481ca91630b1c1d347cb8bc21e643e588b091fb2a4459783c116310d7e47e88ff06be240a58bc01d02d24eea555cac506d22aaa081c10302912c5658b8b14956b2ad45a38b81076e2f5a5a3cd71077a2dda55acac11ae22ad258bd4cb07820ecc58b4b15952e54fc5474b0996122d1c57e8b45034e2c52612c2c507492f763c18c2490f73e347bb8fcf05ce41423dbc7830f6e21ea5b8d4d9146d261e12f89870751160e2c18b7081eb03d45ee4cff8e160f0467ec3b317c92c6e2a58b1a97572c645aa821717552ede3c58b5096bf2d7c10b8bb699f7137c07393ca96b72d6c2724cf7953e2dec1e08b9099d714742714cb199624f8c71f4ce78cee04ac6af814c99bb0acc99d49439286154a66cc78b0cd10c9e1df832699a71e1cabd4ccb98da078c48d80af22cd331e3c98742998707e43b389bf0ec532f61cb82ce996f0b5c1c34cad811a11da654ca1f05a932962f4837699470e5c18488e28ad315a43aa4ca182d220d264fc36b06e228da64cd4031cc9324e3828b5099231c0c2a94c8f8ed21d0a644cc89047e08e47cb4c899cda08cc73f4c85990a32247e9823f1d45322612082451cd9321683d8fbb04863a52634cc691d4608e48114c69848a08ec73f4c2f985e3eec7cb823b1fa530be61782410466408a633c78907f91efe3b387be821304440844c65888e327411a8d3a82d705ac630c1650cd918ae329862b0c5a06aa62fc92d27fa47f262dc92d011a19b2628d4031c55313611f82331d01312e315862d11521f5a624c21504561de62238778987302ac05685fc98671a444f348a7914e318a618c75d0ed2194a4f5c62d13d5098e1d482630ae511f68b3801508f930be807823720f530ae7e88ea1048642f2292c58102d614940128165232d0fae0dd809107d5309e1d080e905a930761d5816512b60e9a19dc33b0d0505ae0b581690e21305e1fa83eb004a072c074835a982b151c26e49338eb224ca609c33526460b524f4cda522de053c4f44c0f89ca138c0c2851f0a8d274615f89d098134b8c7284bfb802a10f25fcc44d1d592f560188ebe96071134895412f825e2c0a4ccc9990a8d13162628ed4979718c4ab14b0b87e6072a43ccb0b10f1004e00480130e7d2a2e34995b286cf2a545458367151d1f9e02d812b0879088611e85b50fce08825e1c45117852f163af8d1c9787113c74c4bbf8aaa039c2714baf8afe10f25d6c313278d008e0118eec975308dc76b4a9995321d2a5cec391004a15540a44591889a16425cbcf5f207211148204b8b8e061d142a2816e970f0fd41bb89bf117204c25c2caf716f32c641af8b0496d7431c7bd844520ad2d8e8128ea5047a430a43cc879146e0dc45b54b0d961a2c841b38b4c96b7) (q (ReplayFast.packedGroup 6 0x8ac3bc87050a0d28362ba857f0b02379c59c4507842a111c115822913ca1de400a80170a0d210e5798a8907662bd2369c10f06cf284442141b78da606da104caab06cd06de76c82ad014e06dc1048bc30556185430c82771dfa39942568a0c841306dc6c48ed9055a029c15586150c3209dc77e820908d6533a555caab06e20d945564b85970a0bdc16f8f62970b3df416e9058911b22345c28e26828b079c0a24f1b87de1cfa78cc047039606e405a802480bf0e4402f4efd937e450a77acae9096e2022508c09b012a0e448e84907942236a23efc41d0fbd021e04389069c4f22347134eef81c2238a776c57f194d2fee1458bfa9b1309f40db497992f228a2315c2ad014e18aa508cd3705c23622507ca1d14220ed45074ead873e3ab2745c6b11d153bae3cc82ad014e059c471418f831e4a32404d4e9101227f267bcc1f19ed2f4e044847a929b12b42548a16929325246004935926a25322eeced908d50826732863f1e2a3b542cd85dd00660822346c2ad014e1e4c34643eb83860faa3efc4a517a517763ef87ab0bba16d47754edd85ca0bf47b04ed98c9a06da4c8c2ad014e287c3b3931e8da706dc15680a70d2f193430a8974847351b44c883a6836f3b6411c81b7054e0aaca018edd0d2e1b4c87b954f1cf11b4e34b81b704720a9c76e82ab1db2085422391a502963a0436981e7125a279276ec7991a9646c44628c489d2f0a9ca014e3d8d161a741bb44f589c613d471e4cef85aa4e046774239847206dc593c7991a96194a11cc2ab1d2e08e48d2814b1d02079c08a892d10f108e674b879f243206dc23582ab0472424476e81e70992159429a8b268473399413a82389d2f0aac15381b71d2e3b640a586d3022a390c73c4e97855606dc1568ed91d2e09d413990911dba08e45968b1902960454087918315ee2a441de89a49d2f399474b8edd1c893a5e8478e971f7e115c6e94edd88a6115474c4ed9836e11aa764c8dd01393b1e15680a707de405a759c08901792c9e5938a91163212fc59741b7a4f206da646c25f16a50986130809c970b097c1bb4a7b865e323419b4261810a0984308475b80ba1e0201ec03d245915a64f78546836f1fcc76385e1054e052c2b4822b1d6629ec0db82ab022a044c916875b17093b1e75981b70556052c08a87f31cf339e458c8af706da2cb2759d09114f7052c0db82ab054e1a5c369814b0ad20454089922d089a1784153822b0556552c5c246d3822a21e436981f519ae0dbc1b594a31cf11a5e0a582ad021e422c2f78f168267562c09941b78ca2192c2f485e31d923acc15585ed0d2e052c15382ad014e045408292d510f22e1c3058ec70da606dc8d28463280647f44719339075629ec13c8f3b1dca3d0417a8afa8d2f052c7649097055a1a5c78b4ec99d8e3a0432582ad105e2d82763c14b0bd20a9c2319403022a4b54aa54b61a9222d8450b4eb3a3ca1fdc684939f11722f5a562caef15893ac65098b23094e2caa756c60d0e213aa63cf92829d4f23fc1684ea38a7e1d1270ac9bf044a450a6dacdb51c291e860f287a1081d25364a68b289d4304ac97d95cf045d08060fd82008ad30ab4053879923c61ad437491bd0cce15a20dbc1b7038a0532745c7670d5e2c6a1b1cb2d160a0d8c57b4e81836a4902506ca0d14352bee57d8a370a0a2bf24f3c5bd13cd39fe43393549cf3327c602836f16f539b608a8c9e9c9b39b47264e7382261d22736cf1504863b52733c5bd0b11398e24880b92501392645f83769c7f18ec71f4e45942612c45944e4388a2113c7584e3f81760a82713d2b106ed08e67138e49048a08e477a4e3d89c6139427994c49c6f33c43084e358c9a3cc21aac9bf06a938ce09891c680cf00b40334e318b32426a715c5a50be138a6304860d0cbd389e78a8e4d047a3baa70fc8ff05a93876a018462989b08d48074b97972e48423adcc4d0eb53866aa38fc689f337c4891910709f213ec2e3940e9c2f16f42f9475b8eb639ba074c0e9075536d66da8fcf05e23fb24c5c98b1f75223e3d0888e9c2b3efc83b82fb212533fe47f82d298eb1e744474c23905e43c25d5c4b3095e28ca38dc71b09152e8e67f8baa8a37138c28d84e4868754841a1878518e92dde5bb83b517452f6e57883a6958b2b145ed83bb1845307e60f8c0707862af2706cd091be537be36f88d31bdd382e0de83aa9c130a6c1ad4c1f877e0ef45684bd793de09a49df43b997ae0ee460f4b91a6ae56545c84ba997523bb2703c2371eb60b9c8054e059fd63e1c17390669c0312cca7b4cbf997e12c424b8a50997f32fc5294c778ca646d4a4a468d8c361a343294a8398ee380454184a718b1380625184bb14e537fe4568f409bf31da41504df79c2600926fac4af09322e4a6f9c57f23ae1c725f5c3c117d531fe63f86529bdf1c444d94b99837606cc0e184f103292a8e5518b99170220345d14deb868e0e540e54de582b60b526f1c30d02b520fea3a84af17b10ffe1ff883e9bc3350c7e94ac595de2b126eec761054137663d98ee09baf1cac39089d29bab0a8431d94c69ba31ecc76d4dcd966e1e9447945159a12443a0acc1590a2934c60dd8d30831b06340c281ca9b9712a4ab34da189ca36842714dc785f236ca5fbcbf7280527c63b789f09b8715d49184c77950e31dc2528c5c91ff039447f4dbd8c5a) (ReplayFast.packedGroup 6 0x8b613d80090c2e18740d287910d261c4c024826d04ee09f421f86fd08060fb43e785390a8a1954231822d00121b0c1c18a9b18720ac471f8e391db600cc5168511079232fc25783bd10010f261e78f26834b132460483c90e561c8413d80090c2e38f43bc8735009209dc13e8c2704f6002430b83c91c7a1cac390804904fa34fc57181a51c1d30ce08787d095630ec45584c279a7e2b8c7388ffe9813012461343c989920f223a0c491016a2b521e4cc6b06fe31ac1548049184e4d5463582a90816012461385f704fa34fc30b827b001209dc1e487411c1e0de44e58f2b112e155c63d848c8e8309f40248d3f18d60f2439382a3081a0aa42058c270c2e09ec0048277280606943e7943f186631ec97885f71812322a1e4c40d04f6031c1e484dd09ca1d0464880e311b2134c217923c98d7012413d800904fa31ac61cd51903c6033c61c814698d70124613827b001209b415893551c7e219c8838225069637c4a3387ce87931d841e445cb8ec2172a063c75f018d2f062518a0081ff03fc1c341a58b8a1a440d28d208d5b2f045e686ad18d53456138845508a632ba570d53d15c20b9233eca4709622f7a288c67d0a2220ec41183cf26e63b9a33ec3cf1fc63ad43dc902c879f0f3c2ce867c99fb168c70b47dd9c7e1f72645ca1309662caa613c46b23d6118a5facdd31a7508b6883822d13a52f0e45f91e68e83002430e83ef0e810e860e583a119fd2dde53384b318852b8617082fb1d26090c836491fa3ce1eec2fb48f9874e0e943ae94e691e738fc15847ddaa7a3ac238bccfd180d1c1e5e182b087731c1c1dc83bf07622fd235bd5e122460e1a27ec12b09fa1d7c35b470796ee2e0229ed3af0a790b16162891e8d6f1d9c3b789428a872ec41688125028d05ce68a81728a7b08ac4f28c270ef103ae075955e85cb39dc7fa823d1f41033673b82e51cd1012613d826d04ee09f406680490b52050c264853d09aa4dfc699915f01f2365c16b83751106446c3af91ad0d6e01e46bf85428d6f0ac45e1947327e2150e5fc8dd08a7b03340a185608997102c206911a80930334136827704f6050409d81430992138c6998bff00920dd44418d35066a132c29e80c511f114f68eb8143056238fc29e854327f514f603b80730a7a19b60f48df880930334136827704f61c1c336871700921ada38bc14109ca1324699853509c6050c62982b11a521c5c3ee83ff221e28b23eec37d27420d2489c8e3f27f51c5e99a83868e0f03340a084e3028604ec13b827b00ee01cc03c866d05621c5c1be870707fe0ac41fb911b0ebe0d6c14c8bbf1b2656c4516470784f60024136827d1af24e848c381e9004a1c1c70947178cda033435bc0f9070d19b68c080cc8b833d3c17e8ff482d71b1c77140cd82d61704024c37507ea09ec00482a5019a03140a0813b06fa1c5c33685a90d6e1cd46a993c71b8626fc02446b78b520fd43ee8cfb1b32340497d466d925a0fd45df84e30cda03f40b488cb1b4117060b5837507ea09ec00485c10b5204ec1be837905621adc6a993c70f4a27b44df8e088d6f16a430b867b1bad17060a0816b06f20ac41be837504da09dc13d85c118a635146948f348b830504272816b02860df409d83f504f6002413e807700e615742e0899f053623b479b45c189ca138c1fa8f370c3a185c29c8429137e44e41ad443987fe2eaa0b5c27b04ee1adc21f813b028605040b5837f070656f464580c500de23e45fc8b4f0b521a849bf84391b9905ae35b8141028604ec13d800915c237ec15480c5070e1b8436f86d90d0e1a4c5fc8b4f1a721c5c0e588f30d2217040b58dee9bf71adc0a08ae11bf63bcc1584dfb887e09ec00483f1081a2a6ca068bf91a02370c983943f2709340634587210d221f3a570c6b7087e050c09d827704f609f479584e519160aa4062807500de0e1c2ae8ae11a022502570c43f00122fe49b28dfb0e2e2b842a34c8ba5e21ade13d827704fa1adc06680c5028204ec64582d711f216a4350937f1ba123e6004833509c635e40ad938305aa23e43364c8b84f609dc35b82a90282033403a827d00de157403c8387191616a437086df0d2633dc9bf8b591b6202c4457953899173cac609cb8f095e2e3235bcee104da09ec13e814306fe0ac435b85a90d422cdc9bf8df30c063cbc0de84d5264e322a35bcee10286050413b82d704da09ec13e83351af2056c60986b718a62b546e84c1384f60024136827704fa0cd427184e502b64e0469a8c130d6e151c3e791c1037647b2770cf551dc23bce1fb82a3070e1b7c6d84ee19eaa16a40a0827b001209dc13e82b126b60fc42068a9b1b2e520c26f86170e42067c71e88bf0d2211844e58ee11a86374c11b8ef29eab09ec13b81411e562eaa79bc4e509c634cc53b932b1a06151c23080250396131c05a8b6e8c0318041ec49cb971e2e3425d8a2a8a4b00241d383a50a4a272a79ad10f1b0d2f560198bd49b631b646d84f2b89c6067c1ff4d159a2a3fc4170906a9e533ca479582e522393cae83482e11fd93ca685d905105d23f3a78fc801140a129c56b4f1d8ece1dbc3b9894296172c2c1684ed990ce441c71f4d4587fe4e8471f9354978738fc88390ec8e0f181489f88f70e0d2eae5d58d4495e749248838460955b043c8e84aab9c8e09147714a11857e27443b383a68a0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c8f8932d10ff01dc2b9c073004909be3af8f1c822309bc2b982a304fa09dc08885f9175621fc53b80491a6636341b78239250a131243fc573009255fa088c04904ee09b42b982a310fe34cc5ff8a77022207943ae91608223029c23581e502221d7c8b042399932119a088c337022204dc0399285047121fe8e28572847308e41ac8a7a8ae709dc13780490ae623b41e790f510fe1e94699833704da0ac471f83f70c7626fc913895a937f0fdc87a87a506a2154c2728ceb0a8d23b613780490ae626fa43fc2b10ae609bc024814b0c3a185c19b83f704da2ce487a83cf0c7638fc43f8cc3029223b40d891c116fd2ce602489bf866e2eaa2b9c2b119aa0454137804904fa26fc5ff8a7716724f6c2a384dd020a044c0f484d32ada44b4a0e8e391c2615ca59ccde71b3d26fe66a8049014e0fd430b861d1b9a26fc77e8b39053619c447684dc9bf3095c6f347af8f5e11aa66ac26f0092045413680a719aa43d45d54cd5820a0b3466a91a502d201cc2fe4dd78f663eea6e6c6170c3a38543e74db183ae50e26d2cdd31f75366684c907899ab483c97e91c117fd2e1617982ed05ea3df252cca3705032e14a56426fa302132453b81e717fe0124235807300ee296402484c9014e045419b8211050209bc9bf8a4c94b344cc0538a590292070c0e2812907223a9c6cc4a59814e17f40828d9905a633540b48a589b3343d45b48d989b3f43d46ccc0f5134a28da52cc8c103d20ac2526d1e9029601dc3a4497b91fe0b32214c42925f625ec453495d92ba3c84a238f4c87672964a7c8a4d0766282241fc83f146d365e259849b18ba2b641e08c0c9b2707243bb882e9aff443c1e74d75884a18dc245495d9eee25747e74d5f8c760f3a51ace3f079d1236417848d0c6e10ea4e5ca351395351600e80ef099e11ea69fc1bd1266123269dcef519ed02e688794030171302687e802496ff461c2704b75a5e23022550cb7515422dfa69cc897105d0a7e14f82289a53225c248490580222412414c829070d32d61ca83e694df0fd49b449ab996a160466d4495895612542568a6e927b029c45589ab127934861a483970aa52e7e0d28490946b348451a84b7173d348625c84b5146534361f982cc9a03171496745838b06295263ec3e707e631f2669c1a50eae1232667c0a71b061d5a665c72b1a01101e20387a498fb072c1cd85529817137460584d298d7113c2288eba98cb0e7c7774c27a73a35d22c1c58314a511fe004939d011e11fa46fc7210e56237a605d4e309c9017e02f802497d312ec2528be8981343cc25984af14c12fd6006821297cb1cd48f049d783ce275a5b9c7b31f9d244e2c0913912252b8601680311cb1047608e84af2a552b7e708870a953f0254516c09b004926de04a809b03b6187c443491f96e62dec1d98a9e91f30ec45464829937e03fa05cc48d091602e474643cf936e0f3a300c1bd036a06522d5c19f09c514462d59184835f35e41ad40e3a3524c1a024c04901c606bc30083c50a210e861a38349074210c40e546c78d8e20a2300c91f0f3618049308d488e2f4d3438b94dd15a11c5e1e183b717c9144628881af01c60124136827b230211ac9378cf70e162b7c18788f922223202385c70b0e2e28b46af4adf81c614440d79181009211ac9378cf704ee09ecaea853503ce04549a78ef094ff0fc41f980f4945b0e241dd870a907f526c686482985f61f7675d823520651c4e62283c3159d1b1e17d867d848608dc744451181c6012413b827b0caa180413d8277009206bc071827d0cfa1954363851117291b1e3cd8db0882b10547e9467d835e012413d826d04ee09f433e851185ae144233ec46b2302002407c8c390cfa0ac43ee93a11e0519f66d382828cab31945fa45118f663b5a20acfcf0d8e3f5a141c7b31fa506be13d8283153606ba201c2371cb50a0e0248511087e0a0c67e85888507144402483c481eb100c141841501e91446024827d1a7e144407186008b07128c25d8a508a2309f413d827704da012407181af00120e0c1be8c3908d60ac44dd851117224aec67b451185621f74883829909224d52201c4150b060a0a1e4d103033e137a1e2c44d1c8506be0d7837f009209ec004827d187209dc02481af01c634cc5ff8c0904f6002413682b1078a31f48879354878b0dd4a4381151a6a138c2a494e4835f038c69991e717fe3024024826d04ee09ec13e9307078a06bc20582a905460de411583c917620b3c7088e2d0a8d0f269788b771c7617e45d5867915c106be1e280e318120124136827b04fa0e1c09491c9001230e41ae85471c224bc45bb951f0bf20f2433e8bab0cf206ba1e2c0e31a66479c604804904ee0f1415482a31a660de41158e711c750f1613e80491a7e038c69991e7181209dc20180bf054a36940f1917f199606e456f8e710789100e1c38bff260e0ac427284dd020a044c09f81e9125a3cbc046852915a90fb62538c0a842f085c51243cf9c0229b424c8a7e8793151c708883e845b2a0c33c9318834b02d441440e3899208b413d80090c2e18740d287870d26012413e8d3f01c654641e4844912aa17cc52b866911da367c3818ccf09b90f2600486170c3a334a071c27d009234fc116827b0012185c30e81a50f0e1a4cabd8cfd0892255433488ed1b3e1c0c26e80e309a656ac0e18d5726a9) (ReplayFast.packedGroup 6 0x11fc4c882850a361d5c8ba826101a2012a130c76704c124f62718387099a194432585e90bc60a9c094927909ca118c8d591c92806223407a812d1e4a09ac6718990899b0a9c0948bc508d61184266807300ee500c1ad85df230d11fe49e847f22a928ce89c88d7230d285e3ba8c30937b0a544de49919d1627c41c348d7a28e0d249df4217947e085c50b44cd88d611840298c7e841f04541078111014e1394271927906ea133413c826b066a378c6bc93811a6a06b490688d70bd21944325888d1322340a46bc5af186211ac58d80730ead133693c82a709c61394107811114660f8c13483e111ae178c2f484cc91af49e427281110b5e235c266cce30999235e23084e30afe160490684251e62146c46b4a3386ea044419a82851466178c2f48d1e94674e0c08885af08d6118468f814300e601dc212893c8a2f1ecc772431b80ee0092107c1110422083c190831b09ca138c51985e31d8e49e413382750a2e33a426644459bb6362c2228d0e899b13342a38ceb163528ce19084e309ca0c6c10781110d1a09d493c851719d23cc228bd2c503b6145a42ac7b310a91aa67fb8fb7088a3d420d7d2fb0d5104b61fa855316b604b40d7471b9e522ec44ae458388461c6a0b5c16b1dcd0fb62c1940109760fb245ec8bd08f5256e686895a9417282c57c84a515f928be5149395146528360058017100115a62b483e6885310a451b411184f604424d3d285141a4d6a4cec49b09622e4a49cc073110d244e18f86e1246523966ac8bf28b971d7c2e548af874a2da449c4525827e00ec09c810d1d911476115955d232e34aa216c3f514fe21e46d44429946614145174193a16e414c85990a5217a064c81043c99a3617f2141c8e508c50446088828305560122141c26d04fa044421485a90a3a186c30a864d014e0f243478377241a0c3c16b942724f210fc2358461028601dc03984250b8a157414183f31c220e9429281bd19f50a0e13b827d1bb2193430d827709aa241c5b08283115e166442b87b3188e3d2c91a8fcc87931474324861b0c9e10a408883c913da0fd41c343c98a3a09b413e8277022210a4327861b0c2a192432692790c7e029c0d5920d0b620df43439427087e11ac230842d028601dc212855d133a137c1e489a707e6244a4d3c0f516c222bc4d98def0a4e3cba4cec55d0d86151c70880f5059e2d8445789b3188e2f5469e451d80920442214c11104ee09b405380490c3218543268429022a0cd41ba84611bc632cc69a44298222012430a8619014e193c32689f30c92186c153838714de10a4a13851c922738441d281bd090514764e989f32906118453a84e328060ddc28e8912925706d40e1892b02910446088827704fa09b40538115066e0cb44c4869b0d42267415386150c9a1d4419b85a9065a0b5c21f80a708c2500c2128efd1ba211e471c801d111126760a580770b52029c59b8d3316b24dfc5268749029206d40f282b10f4a37cc4ce82a092df2b0c24c8abe920f51d425883b28f9f1e1c37685e512c91a5e150896f12390f5e7e8905305b641e2088c11107ae0aac54d957f17290f5e08885a904ee029c3e7864f054e186c30a86490c9a49e434b950b1b864c1c4f68b8707ae09c42808879120e2bea3e7c11104da029c1588cc3172a1c843958be5134e1f3c3bc8a34934f1cac15883f7134d330e0888693022216a413e826d014e2cdc5ff8b5926fe180c6678cc31499333e08882b10b524dfc6bf49758c9a25d24d3cd5f11a5044613b827d014e044432786190c361854155864d134e49e466a865d113e333c51b4cd5822209b413b864f0c32186c30a82ab0c92193493c80a7134e04140878ccf146e3354476c5471b3223b417882ed1fe1335687a8e11224e274c64c4ccf934a2024574c4b115d1302664c8a7721ea0fcc45c461d884a355a298c0891aad11962329403036d044605381110a621e7460486170c3a0702604c1110a621e748ca827717fe29a4ac288c5199d14c608880a70a62185c30e8791038114c629884e50222029c5ff958514d214c4158827704da56a46048ccf94ee2eaa604c6b5185a4a3c6048de7006e46941d5453197fe044413e826d014e1bac534958510e624c4661814b113e2934599807700e614c2661c2b1014e041408981e9123a30246f9910708c5302635a928f118a088c6f385df85923022103c59b040e177a071c0e301e932e632e8de721e91cc630b87311ae1328e137945299334c5432e411daaca0472648d38f199d30ce2a28c32991b022c6894b398eba2ce214fc055053d316e3868c8c97830fc464841dd813207725c5c3cb197125c60fe8970935b029c15689ac9223029c156891093630fcc4d84b858e0a2e2a5a3c3e3168d1efe3b787be84c7098c1d54b7f83c6316a23ec1f908f926760fe899c90bf021442f452f801214ba4c3c98728392ce63b48ca280271e4400949c386ba270a53bc65d241e43d24dfc4a715b520062138b9e858f200478f84bb10022f0478f42c5858e0b12074c2d101d20b3a4c5c19902ba058c26949778ec2103a1f5c3eb06ad145628a8e3e8d3f12c434f41318b021ae4098451780e61572088c04902210d9e10a84470a2d04461b3811091db3f4417a90c08cbb19745c288ed12ee3d22476c2f105de3d4a32ec98b0cba3f1c17e8f4686cf029c13e810f03b6)) (q (ReplayFast.packedGroup 6 0x4142fe835f087a530426d86930d0e2da4ad480f50b5244cc00482ad054a4d6c1eb844519fa355c4a04445985e153c57b443d86be004400480af056a038c2fe810501fa04dc047913300f2078c15686eb2b0a29a44ab825d0b4633f42f988bf03961e6c046849312810d7e00880af01c603f4047913310f20d7c26d8f1286bf21e4156807900120ad42fe8105003e097664c8a6f21e9038e07e808f00f201d40088009015e038c13681e30292049415687490c0a26e437584491ac5038e00880fd015e078c0a48125011e01e443c82ad226609b400f8f2b298253d407187351e25023e05780fd011e36441cd408f81fa01e405782b5002200240f182ad050a09742fe83c9011e1d946c9851684bb004414280fd00ea002405781e302920e440478f30803f17dc6d38f14802309ec07e80c5003e078c49680af002203f48c0807901f23cec226825c837f116479f401184f603f400f81e3018a24b407e80c5055202bc0f180110ee61d943bb81c50292045463e93430879004613980fd00f201d400f80af03c60ab40e588c1106a049400881bf08920d7c29b84450d3650a2222c3e705a22f5a1afd3430d261e4479c876f0726120a008c01f03c6072c092883501fa230403c807500de02bc156835f091a10f429b846f0722004448684af122110f61f1839b90f23c5a0dfc1250dd61a6c0df435f8bee38945fc825da99e3c5a0dfc6eb23621a4ca60825c81fb02bc0f18a4c819f2ca449e8c3c803f02bc0f182ad0376033c26491a5029204548c083e702d205b42c2858b0afa163c00f886f1e6103ae008835f1e2d033e15480af019e06ec0f1935e819f033c03c807500de06fc0de80af03c60ab407585f701fa17cc2be85a5173a29a4046839a81fb1614358816926860f9a075c1bb015e078c13d80eb0dd6052426d8f3c81d7033c13d81bd037602bc0f18149020a3c5c79888790e3e2dfa067d1a5015f033c09d80eb015e10f407e8d6f00f205040f182ad08fe0dfc1ba830b2b7a01244a287650eda1cfc5a7844707e62e8c222447f819e04ec07580fd1ade078c92a82a908fd03ae067814101fa35bc27181f7055a05a407580491e6110f613980fd855a012407e8285087a575429a89c0887b0ab402480fd019e031414280790276078c445843d0395222e156939f1b26047221ec2ad009203f415280cf018a0a140048079011605a4a59939d073720bc08e40fd85520ab402480cf03c603f418f843d0ac60f9c1f9813b03c6031413481cb01f2446c0b4839b12be0e1c3af81f928c510f607e831f019e04ec0f180c5087a24b40e583870ee61d943bb869318f910f606780fd063e0ab4024843d07ce1ce479e443d863e19d41ae83d312be2f5c0b48011122e2254445890319be242a07ec0cf0282139407e853503c6158c27184bd055a012409d835d018a446c3b2843d039605a448240fd819e04ec0a081e3018a03f41f18c0f13d103f615280cf018a0504271813b03c62d641fa892d01fa2efc9fe88a71b412d6613480cf018a050427184e5055a012409d81e3033e15a427183d3120a27a634181ca920b03ac79848c99a8633846f040cf8552033a0aac5231959033e48280cf02aa30e2067c8c9022604140f19427019d24164648115055a241402486b709ae3cf2482c90503c62d6423185bd13d12ebe5ed8e11033e30525c3c6fd13352d66482942711912b0e00a8bae920b0ab40f18ac2819f24140674b37aaf62bfe3af8767233e4b02482c627078a241257ecdf1054238fca584af98a36134a561c14f02392afe3708d668f733f5475287b9204929fe1c885fd029129d61698a6f9c2601bc03a897103fa2dfc04692fd07e623021ccc3991f811aee71293f10d7646b2526d519029928d608788c983c62322519ce9f1cde0bec75a45979fe6166c2cb8ff6942f37d46c049e195421dac55a49d38cd217da25acaff096a2bf24c8cdcb1ffd24f62ec85d51875232694480ce8e8f072c47f8c8c8a2f446c08e447f94de251221ec0111192240c485880d122d0e667f78233205d09760dd83e7075a07ec12e839082d305a4630428b8252051a107c1c301de0692025c111014e083c025847f0556050423581410f260e4c2f685e30bd21dd432583871e36118c39e83f513a60e6496e828a8733041409f810f0f26135c39487330d6e1a4421e8015008e11dc0b783991321133650f8eee88ff012c088847f041e0aac0878139027e044c266838707ea3b2479e44cd8096083c08882ab0282118c087927908fe151c153810f027204fc1c383f502263b242668f3085170a2c2fe44cd814e148c2ac8047112e3aca025c11108fe012c3c980a7142e1cfc13c843f168e09cc28b447f8bda349a025c04b041e0aac1c392fb19ea49e408880a7054e232c453847f07a213d223fd2fb085648341fa84cd00ee117c23f87471862382a266c46b235617a4328864b111911fe03b814319420092096c50b1c39012e10782ab070e044421f82a7009609a413c827308fe194432584cd0a1604b41a485179bfe145a266c12907ea118c8d591c9280627841f3447f809609e4153820f05560e1c09484e302222f14230940306b644e428d8f3080970a9c10782ab070e0fd42718111087e029c26685e30bd219443258a7514660ddc2fd893d00e601dc285814324aa117c09683ff0ece) (q (ReplayFast.packedGroup 6 0x4063809298818f04049f54099818e09f406380950132189c1f28009035216946a481df030e05fc34985f7020e156c3d741df87ca189c0638099035235242d2800924fa077c37086850d22164c21e46918012197c3d68b7483bf0f9431380c7013206a46a485a50012297c32d945b0be247ec32a85bb0b7a026c1f28009012a510c0ef898b09bd077e04c81b503be1a1e13588cc8cd71d7c9da445980121162063c3e5018e168c2d29582818f00441f285450cd61a4cac180c707ae4d0a335c3e50a8a43e4313800924fa17dc2f8865b0c3a0f3a32ac72d0e46234c72446478f121b42060c1d50181189e31386470a8a18bc30d87932a120f9400487450e861f442d283ef10be16f44cb84928c8f186c3c9950907ca002433585a50a8a024c96084450e86191c377885307de16f431386550136217c24981070349189e2a286268cd7186c0d44655850a3424882882e8c8f0cac9174627855a0f9400487930c361d0c3ba927d21e1184e3c9865283530f94ac14179835205e2306c7550dc9167e8138f9705d240122c7c03702910e667e08f9b0731162e65586cf0d963fd21d0c3a1161515f62bc8575253915963c985a50e42184c32389831c91145e00884b580725622246c48d0969012e156804a833722dc0cd44c18d76499225ac42309822274248448d88461d843b7941a85070a0c235447f88aa395a22cc7ad133511163b08c8e887b31d415844318a6a131c3ea85650ece5092215c00f002e01ea1ebc61b00910e8e02680bc86bf06f410742b5885e328a12ec34d045508c672881e384863b920eec553069a08c20e2c9f106b506fe5678c05186e12fc622419b99fe0d6a0b4c8b91d5a154a081c51b1a1103f630f814881d71d843b4873e81c7049408140cd86a61af494740cb837a5344aec40c58d2210ea05fc91f015f02bc1de8ab0812f0b5c1f3408b8e6a1cc203cc08b086218341d14075906e2a4456785d5159901be456906f1fee0b9c7c74067811a11e200fc29b13990046008801f00de078c0878075013215741f081dd00ce05240948125114215040e283db13c630cc4908079055a09cc152827b01d64d6c1cd8097089235b4682871103561b7445f4097855a547c04b80bf098a0d941b58b6c817f113484a8b02812f06fc7ff4067803e01bc0f18011021e01d404c855d04e61a0c00f80c500de078c008810f00ea02642ae82ad009204ec0c68f3c803f004404c8a350023004406482ad0196019ca25812903c600441fa88dd012e0a2c08288770c4e1fc42fb814d06ba24b40a891e722a217f408a803d087e03c452f8279054a118c096842708f2007c26492610ef61ee442a80bf12de525c1df849915b502fea4e83c318221264610401f80220ab4033944b019604a40f183f511ba0a2c43b85fd0bee118c213842b04f2025c08286270fe217c42ca814d22be45440218115007a10fc05f9407142e03341de801f01c6066c28286c481c752e4573401f803e28ca066c0670252078c00883f511ba0ab4065828b289621dc2fb8115087e00f404b81050c4e1fc48f38279054a04b43dc40cb88d6038c00880670252078c1fa88dd04f200242fe82b500ce04a400883f501960544154827904d609d40718105022a078c46e83c5019a132493095d50a6a33dc3bd875d02de0e9c1a2953d163234b454840cd8022038c1e2835d00ce04a41fa80cb02a20aa408a80f128960ab4a8f80cd01fa527460940fd8f0a529a071c0670252078c0a340cd959a12bc56540c386f247f48a1875f0cd6317c20740678022032403340afa9ae2af2055c39d12f5024e3b28aa680cf004404980670012025c0f182ad04ea09ac13e82a5055202ac21f846b08c604b454c88870b7a04548af83872a6e1b8c2f58f1b175e03d43dc40ab85520a94008827d0186024c0338009012e0e440f180ab1532221c08a81050bfa0e1c0578cf7166e1a4c4cd80e30e8a1fc48e38769189e04cca5b40af84fa1fca055c2a9054a004413e82750126019c00480970722078c1568a99110e0d740788115070e54dc05786550196054405580cd238e1ee2066c0092a7a441caae8d29023902be00881e300ce002404982ad04ea0a941548a99012e221c08a83872a6e0f1422491c70dc22ec4057844d2ab102be15684b5089a3ca2056c0cd05c20bec74940ab96322bdc5948a910f1e5272047c3c526e21622033c2790021007e033802d0b3d004605780110012007c0e180ab015a17f40629204803f004400480af03c603f400f8129125a05240b48115054a2b744d391fd22861d7c6db401f815e004415480fd00ea00240f182ad003e04540a4812502560e44047868f0d461a8412e835f05aa09dc196435fa6fe384a12ec011001203f403a80af03c60aa400f811502920e44092812b011e0ab403c869b0bee0974a6781bf837e3cea12ec0af1e2d023e5ad833128da379200fc0fd015e0ad4008800903c6023ca1f812b029204142fe8a7506be007c26c91ad24ca31c43b98ccb260d007e07e82ad015e004415a8079011e078c0958149020a00242fe943f14ea0d7c899825d003e56ac67e86ea803f21e400f435f801217f45b483d706be36444ab83c905090d7e43c835e87af00249b184d9050a46b43b983c886bf038c07a907c81c72bfc38a8744811f03f403c80af056a0044004808f01c6) (ReplayFast.packedGroup 6 0x233e5468ab9156d113e22e844e864309dc19082751d990d2e1a589e4919b1a4c5c340a3976a028c5f048b987ea1afc42948b78b025124117480185ae2c2a3aacd5522460b422bdc12b11ba15ea001cdc705f2000a10dc21b135d1cc600487308c1318243aa40c383ca030a00cc01910011e5604989268a0b1e54282471f8ede1c7a063c125018d22b602a8bee87970f2c5b2416582ca30923b6c76d1671145e22f85169143186402441d983b200446d8489d85ae3caa1a1d15306850b160fe82c487d751741f54895806a334a446c0091c4d222e004888c90ef0fcc60e457b802215ea400c00b100104ce2de813290d307ec6a8485582da1c3c5a948478966126c61445058e0653c20e9c1d3108e2f4222dcb8d17122504252845a834f2c242828b071676069c589484d909a1b423a4cdb915ed18de31782ad022243c2298c47b0a6211d22e2c9a50e9114de644955482ff05fc5908b01077a2a5a227c44f1cbd10ce60084bb18050f5e1d99475096e1c2a058c637105e070c1eb81b5037a02c46ba8d9308650f5e1eb8637016220bc1c2910f02420ac21ebc637105e070c0da81bd016235d46c983d70867163c46843d790aa18dc41780b5036a06f4245842f0b8a10cc2de80b11aea364c2c085750a6e0f5c3098b748a6f234401a842b02823cc413d80491a22215c5ad864f055609ec352853705ae451c76d89070a9e1eca42ac637105e06d4058910f10a9217e1ea919490ab159c8c082b08fe3169c46d47e19f1e09f476747d180a201ea0c5c485031623a23bbc2db03bd016610a8447271e015402c818a8ee7258425084b717251d960de81b5032d10de6f88e3f086e2bf22dad281036d040631a8100885b0dc41b28bce87ef1e6437443f1887e374a103c0110561024e3b2827d012609e4138827507ea1dcc1f880650ff6168410386e9065e21e46df42078066111c10388270fca0e341068235121205040564207828232c20e4cc99272d024e13a809307ee0fd4881844704f2072421686c30ff6349468a87e110d632bc64b8c9d0b6a0b8410341c98392024e00881410125072600881c887ef00441fb83f10eee1b843e882b1088e08540db47d18eee1b8404947778eee10b4049c27901251dde0e4842d87ea440c22382150ee60fc419280fe8393111c10a877703920fc40db8686812709f41f883f705621dcc08787d118a656d408a84db012610b23e8c011021e4a322b9c0110221107e13382751df50c6e2d4856511bd0abe00880a7136d083e1658383055e076c7ce80f30dbe107c1f285730636083c24787d113762e623e8c2cb01bb004406e420f8022352400880a700ee01cc3de857303b621a41658383083e0f940798f9d26f60e1415787cf041e26cc14e82b0841f004405384d50a761adc107919728e50c6e9bd8215088e4b8403b91d70ec61f3c9ad81e9232e133c18d47cf83b60044053807700e604ec0c688688637004405381c3251202dc05980c7063515ce13c841f8022076c16580a723e20574928819901361bec1c8868303160f3c0088385083d06660ed8011014e26a4996887f235505760ed8011014e06640ce91ab0102057401a85728597004405381db0292052c03b839123e2076c0a4814b055e352c7ce8011014e01dc1c881c307b62bcc3e842af8022029c0ed82af0dc2052c7ce86dd059617ac3f8889f07b609a41588df30f9d1fc600880a703b60abc3708149029601dc04a8390855f0abc247814b22320e1400882b10dca152409382828dcb38fc31d826b17310abe16581db1f3a49243728011014e255c0ed807300ee2e7453482af0fa30044158825905411b9600880a700ee01cc3de81db027635240e542cb80222ccc1c282cb083f02ec15842cb80222152079c1db0022029c1f98161021e3e7407986e50596051c478814910b21b6c3e887f10bd62bc42f280770cd2107c0f48025034a22aca348b16883f0f4420f47f18022076c0b083f311a200d471647d1814e17b40b3862f0c62314c05e42cb821e0b2a383c0770be51b9608781db07061b92079c1db021e03cc372c1490597076c00880a707a238b48f8809b072103ce079801103b6043c3e8813b11e2058405383d11c5a47c4449809b03320ea41d186e509aa083a079c01103b6043c3e8816107e6216405380f305960f4471691f1145903ce1e881db021e05840ca87070dca03ca383c1db02c2043c3e880111f3a0e0c168842b070a044436f81950332007409d88f107e621643f880e9189e1c1c47a82a710ab49441e74707a36a1c1a3f8c3f3073e095c4d983a30fab122423047d1821e123c09381db0022029c4db8e2c8f5b0044053855b0e951e3e88189368f0b09ac1d54755852e18f23a4c33114b105ae0b58ede874322e41d047438f4e19723a0c1f911fe1d046fb8cfe8e8307e447f834f12d60092398c93b23810b0e11785811c3d04c6161813084bb1d9c3af877904b91c7e3af834912b51c5630d8011022213245ba4711a362352c6be46cb836a070c2c746c58e8238e235eca71197e0dc45b046bb94ca29742828a608d470ab402446918bee48040db42bb85ce0aea342c27b21e9189e008845f2b1110f60288d6a83bf3c2413e906e8353192c5cf407b802201ea0c3c455119d000e890800282ff05fc1e183c115e905fe54483bf151d041e76e94af1ee9)))) (q (q (ReplayFast.packedGroup 6 0x76c241858f22d525ee1398a9a92e722ac469431b8e6e002418d48a393b2228c3f082e703bd228e17488a2898b02c49c291548247048c262496f837a055463d85871aad25ae4b58233048240c24b1c2b90247048c4b1496b9fe608ec7cf49639dc608ec76841238466048a0fbcec11d7e08dc765406580ca07da2bdc0650af50d2e032834a807b019401e496180ca25f2161c06505851eb603287ac8f9f01943e7418b80ca062a3a0c0650e810c6e032831a92af01944bf494980ca258a043c065010d19560328654833701940cd456580ca1592388c0650e21031603280c4874301941d0494580ca37aa0eec06503b91496032852481570194055416980ca05a200fc065003d250e0328d20899b0194266494180ca2afa49ec06513a51d1e0328746879301941e4451d80ca1472493c0651d91247e0328bc289fb019427e491b80ca3bba48bc0651e3124460328dee921b019467f490b80ca279a100c065040124260328e28920b01946cd490380ca2efa47fc06511fd0636032818c8c0f019430348f580ca36b2478c0651af923ae0328cd891c7019467d48dd80ca250a46cc06517391cce032873291af01944f648d380ca273a468c0651365230603289e4917f01944c648bb80ca2612455c065123506e603281b8808f019402348a780ca22aa42bc06510ad229603288ea90fb0194471486180ca237242dc06511b1216603288d290a70194468484180ca2b4a41ac065106920b603288c0900f019445f47fb80ca22ea073c06501cd156e032855a8f87019442c479780ca214a334c0650cd113be03284ee8cbf019432f455980ca15622abc0650aad155603285548aa701942a941cb80ca072a3b5c11105091c6614a948e8d0701943c98703117d16d698484c72ac112de916800b0b69127625b849d129112de4a484b7254d1a060298d6a8c7b0bd43f045fb80ca021c132459d88a635822c5c37d03231ad43cd95a903ce06447ce456d821a227a2b5c56b04fa09ec962456b8c9e192413e827b055a044430a8c532476140cac7800b006e344430090ff1ab515768a485028a1b1d9c4e445038a060472244c06512fe53f20a7c13f091209a40a780650dc60c343348eef0e0a019418680e10e3e086c77788d702d1053e244830d0dc615740a0826b04d2038438f856b0c12053c54d82b08913019418680e10e3e07ec09f850d068e021c2b6855d0b1617dc32d8a5f1bce0e7c1ce85530ab6072c244863c8b1701943258c65117515b618680110ca2103432d8df905611436186850d081a0e1a2b5c0650c963baa2aec06504ae0a5c77744898912118a286cbb10436192c32d450780ca2b8c39289128a0301940438b9c890701940ed897288ff1e7c08d4447855a186430a87990c9a029c4f943f595161a4c38186ff181507ce00880a703e50fce0ed855c87bf01943af87670ede0eac777433b8ae617da19ac33506160cc217ec30b24b90bae2c387cb1b450b6631788671cc509c67bd827d1d89094e34d94ec84170bb416c82ef1e8905de37c878302ee0d745ee4177a69605dc43e80f1100e337419941338c5e04cc8aa41f18b1635047df41c98022365c40440938c5e18ec103407d876e2912032c25300fa01941398683012633b2032c1c903e20194341809310c107260f8833b03e2094c28081f10392216c3f2838d0ff507262238dc504e1019603e827304a6111c692806505fa1fec341809319da33e4664845705d2143203ec25303e201f4223845105fa1fec341809319da33e466882fb041501f603e827d190e094c0f881c905d6140469b8dbb105a09c219dc683012633320e4c1f104a60d7419d83f307ea019417e832f03910f2e6e2845327490cee1ae825326e90bf619d80930d0501f603e8683012633ca175c1410d05094e12980111a91094e129864d19e5094e04982750d0507de0de81630905061e391872d0ef103de2df8e32807b22fc37640278f2e102c1498506800f0c2c01e92551cae0bac1858c5724aa4d9c0fb8007245a009c01e8f3b08fe44341338eff01ee3c1c1298f410b3a0bf40c34253861648b4007871f0b4e09cc13382530f4e16dc008844507964ce437781bd064103de06a82e301ee144c3e1856b0ada2292175c1f7000e0c2c916800b007a169c92a8d9d1e7611fc78388411e821b8405241f7861600f462b8ecc800f0c2c01e8c571d9a0c2c9168027007a315c92a88f5000e0acc0fb867505d609cc4788e5685d70bac23f868083ef0c2c01e82731e820c2c01e8f3d18ae49549b385a703ee1b842fd923307be297c32a45fb8b4e0c2c916800b0dc223d400380a504ce00f4159817103ee0aac32882a7070e20a491d88a722223c9417189e088371dac5504007861600f40038f070616315c92a9367245a003c01e85a71e7a3d04129c71f0cce16dc20d87a70e5a1c8c2a9871915c5001e47a830b245a003c005803d0b4e495448183af05fa3c1c72b847f27c616744d5881f23ee48d43f680071e66067c8c38671068e0e241338eff1c22094c26985fb14ae3702481c30b007a09cc79248f5861600f479d46818b3a1a02478c45516d523960088b74876b2fa4472432395b60ed4559432198aa0ac2185c27504ce443413b8eff064609dc190830b1e0e00c46e4432384ee0c8c7a048e9887e562485348df8286446a227c44f1f4d) (q (ReplayFast.packedGroup 6 0xeee0a6916d024e023a0c9c03f0022052c41e8852807f00e401f814a8217042c22681928217042c44f40a39226028a0f9c011002a1d2cac79354832707940c9814d024e103c3af85c5011e028a0c9ca9b0f4217dc0518011032600dcac48bf8832700440f28a9b0f4217dc1519135232a20f44f28853118200e484a8e3a81471e848ca8a9b0022028c0c991350bee42e44c88241047609147e7901f2bb63a7a0c9c0a303ca103c3af87a1232a2a6c2fb85c519ae0eec0fa81930296454464282a3230607cc4d28c6916be403a0c9c0a303ca103c3af81930f8e00dc39d8afd16591f1e0f28011107a2b9c32e803910a50eee54d87a10bee079400880e3022a052c41e89e510a600e4617893f13124d6c14988c305a9028e3e3954f03ca103c3af85c515361e842fb87c7232a1ec400882a30146335c08a883d13ca214c46080350072048a051d13500221c5c00889eb014612ec5098a6713fe0da41dd8a3b13a2291a051cc4316562b341dd8369014527ae5948acb187e0da41dd8bb313a22f7a461c1e5081e1d741d5811510791f1e54d87b10f8e0794207875f0f4246543d88011139600442e288c28e772a6c3d085f703ca103c3af91950f62004401b9589247a1cec3e389cb1187230c1e18acb13fe12ec56648c3965e30fc1b788c322691f1e3898a368e77269438b45c582561f1c27f41938f422a6c2fb80110b8a00dcac4807b00a2465438b89a509b2136c0c947178e7629922e2c1e5081e1d7c94787a1153617dc3d88011029620f4629885313d62ce401c87170e9230bc8eb8dc30b892ce60a58009113e00d44b64b3795ee054e58c8b0502a62c42598c271198a114c43d4b2d8022440ca60842b02952c860088794962701746ce4b0f8afa47ea584c5a719812c1e0ff8c89189a3a523e4c4430f92491c9b94b01929217f257ed1510fa2450a57ac12927e52b9e0f289e5166636aa571c07300ee24ea570c115002257540a08ae10092193413b810f04f60aac1e28cf718563912564c011014e225c6ad4327965e2ca40088a1303ae2c6457b835d070e2cb4193867919ae348c66f810f17422b22570c6a302211cee98b8c408e4f004408887270a7e2dd2393c73b0e4e1cd48f74ac183b214ac56045418a2a0a4c76c42f18a824c0a177c2f105de1f824e7c693139d2b6e636921c95a713b43434abf81f24d520c4c5bf18d906060c0818903952ae60198ae0956f211465684772716353c0e54ab383ce4d3a218c53508612ac68cb8806954f1e441c94aa18f121e0c63c4a99895a12ac54343978aa60e5c43e43a185ae0e8432e4a97881a1e92547d4031ce12a3617c82fb0fc125364a68e44951709e43a24a898622483a3bbc2f50eed29d64338c2694df388c2454a5d861648b2487c90f0fc1147646081630a390fce12d82b08387070c1f94a5984e600442d3803900f6236c2fb946f009a2a6c19049eda98227b2526ccbb050916d62da868b17fd28d651a8f72948b0a6cab14a3584fa3b0a4c1c273130528ce4f08dc2945b1b5c303886e942f00b40198e4693fb0ab4053864d176d1cb6391872d0aa527ce1bf885e91f7079409583852572339c47d483d836220f24f6d003046e412a4f5c75d08120ea24f4c2691c7d279e14c88fe93cb079409493ce8f8f0044053812b22d646b40a4805318a61f1a3adc0150eb526de15680a713d526c626e885b1815265615382288dcf1b9c4ca89af8d6a31222a5c2ad014e152c654491f88aa114c75c49059a5226ba47cc4d10d4921362a987c51209210e01d89b68ee714fc878450d855a029c28689b08c7b0bcc31e466383ce24b222dc77308b5198633186610ff51de608a814b0c9a1a8415689a108560cc43358b511a32485a1dbc8430ef22a3c1db8b0e8ef30ef447c472b87a646f45a343ed9b0e4c641b683ec8e431de48b345df83fa177a227c44f13260be4a944593855a029c2a54001850e00042c945658e421cac2b2891e80e301c442649e380e22e92427c071109d1f6e03887da93c31cbc392855293bb011491149d9a4922cc2455c8ab045d274e0948482939f26544ee49cd97223cb467b43a187420ffa437c5a510b20dda36ac1e5269d180e05385fc8b6b16d439b831b00121b522dac86f1a6616d218dc31b0e42197a2dac6d50b4a570c3018376886310c43af875d0b69272640385f49383114c8d946038c06197a4dbc09d027204fc4304963819232422b6c79b0e9d07ce1519228812b07cc04a835d04ea380c2b6925483e707cc13c888e83e707cc447cee504663bda0f9c35d002207ca04ac09506ba26dc447801103e6258c2b6889f1b22099c09b8879019a450c458816107bd07ce3ca809b03e526de1ae89b6937301dc039861f12d926de139827912c5025600880a706ba26dc4b18795013602544b649b780220ac41ed827506ba244e087889e8a0f244c397850693674e8414d8668935f4a2424849a78876121441a498d96ae154a49cc00b002a24e24c5c1db0022029c8f88886930b043c0ae4983a32a0ac20cac011014e07a412c819492ff26a40af8198891f00d40c18852855f0f848f841c38022029c0858137090503f60ed8011014e070c02680b501f906561c881ca821b043424781272356076c1f082af032908160e7820480fb27f403e8a288d5f112435783f692fb00d454c458f8256) (ReplayFast.packedGroup 6 0x1cec9378a928e7713248c0873b10562cfa39dcb1d097e2d2a084c57300e604f409b810910c21cea301cc0507822b3a2d0c00b002a088c3c041559e7a055479844e7a8060b62240c2ad014e1b6c0b3420f821e083a221c0110c050b0e066935a834f159c0d38afa83db07b41618ff70902110c01b807b00a240d41198141213d110e16185a109023fdc87381ed0fc200bc008842b11ce002c029804d00a2110c8699035082e243c119881f03be427c3d48961227a231c27390e30ce23682473c1ed1ad63d02240c2c31fee3d0401a8dd30887439c229844321d2189c86941ed83da3fdc161c2751e8107b621f81ff0902427c0a081ed0586243c81a88e703bd07b6240909f02821f840ff8011014e43a416181ed206912062408b6d8c7a112a240cb211e810b0e00880a7087e3fdc09d8141028601cc03b90e7121e4dcc0ef881f0f520b0c874845f1e82434c43088c7004a03b487142c3887e12020f6c2c303be01bc06a814103da1f825b5c6eb0acd29ee53d82ce96cb0b5c65c4b298b7a481a57ec5bf05620a4c4844aab9556090411f8e5483db166c0f648a38dd628da011c40500450bd61a28cbd13650a064518afd05ea2ca2083c10705011f763ee82e496bf09cc8ca46ed8f0e1bb25acd35b12b603325a9c2ad13212d3e0a68149169b01cc5804663a34a3a043314b4584b221843b54b3b8022029c1c880730746120a585c0990c252a8600884ad14a52a662f6859492733ba478282371da523e698283c125b118ae2bf8bfa83fb0c34070871f03f916563cc827d0c56349a1edd5cd24023bf4a67415d87c2057215bc077021901a60348334833300440538938823f0adc08f83408317062c550810f03b60f6c8f882750331062e151801116160dfc155926f17560f6c9ec81db05562a64550843f1616051c087815d23e2066404d8011014e01cc01280d1168a04ec1bc935b03060dfc0b8889d0a8a23e49198d530b2a11840c5851321be2cec5a4c2371eb52d169378b418022363259dc5131e952c2e08781db07b62a9e8f88b388037006c247932295430aac4c5d26f11c9051e08781db028e262c04d8d3095330aac024801102220f6c051494192820d6253bc58716ae181a4e1d331138644d251dd1f90ddd176e15680a71896176a466c4532269211e3bb8f1081fb03f4740459d8616212a032c1b100c91226120859c81930324244434b83760d2a01ec6b100790bbe2568846820f0bbc083461d801223322c2c5750c390d562c283548e1b1c3451d42018bda0802178c78d154107860f082f092d71a4c553475b8e562eb23a0c00b0eb5185e2d391fa8c13192c30441018c2e0402055c1bd0155006600b8018834f0b5c0d344cd8e822c2a0fec1fd09991c6e38d8db486870fe41a142b992d60ae20c5c18b22c919562d2865482f3073c0bc40cd82520332047c43f011d22be00488ae8c3b160430e452585ae29da1e4ca9916ed0d4e0088524815706c405541fb83f60f2215fc2bf06a5256e4ad8351072d2ca616f82f71e892c7e51a8b1f048208ec7a14b1f9e9e08cc7ac4afd8fc2077c16e88a2952b0804900473d8f26186c39e49bda70a37c40db4839880a104e209877710723b9a1d6c011014e2b8c03b89bd0759286e50d827904fa430a50dcf2304f63cfa2b3ca9514362ca45a28a9503d6159c2598b48952b2bf458f8a95165245245a24b1f96762d3458f8b29168a12fc23f8b4096772ca42648b4494370aa450d4b2d91162cae57191a4965300442588a1a95fb00445a484b314350a2e1c381e705152b2e1e380a2905b0324a7e8c53087e01fc040882d09121ecc064811104f2291c561ca3505f241f2523c2f305da09c24edc2f705ea3d421e5c599079525068fe86b91bcd2426142876b240d234e392872f11a6007c39043558aea15fc112835490730b7c76947cb8ece276c1ab83111235116e2f18ca486630ebc07a82eb84ae0a12100c5e10bce004405382010db610ac4aa890918a61e6442682eb27f62502175c1211ab508062f3895500221e6407c8909166617840538201145a308a100c011040209a42f3895512121934629842b0f32029cac281c10e9e38da100c011121220f459985e70bc21e64175833112aa0a9c07c888b04024e7432e8337105e116a198c83905d72424008883d0856029c92a83bb0f960bac9388c2d05aa0cc251dc25f074d24260a08909006e29a407c80112b1224a42814909806e01ec008813d0f8619342f385e10f321b5c51d85871212181c58d810f0fdd28ee2f08799014e2836325886e93ff0e0c42549f181460ac24f5c949021102360d28025011a20ba4c4c011014e28345808d388c5b18c4316862f1a0e5252046c08d039525f62d388070be124fe23a8ac308ed244e5ba915521e1230ea01955d0921227e8898d09090a2102419c27d0ae609dc617889f0a9e09dc0088832913f49e402448339e462ea472242c3868a0b0a3e3c11504251e8615688328e97197419b89ca87d727c41f542c380e6050c114829912c22b8c161473b810e0a12198c69b06610eee00895da83e709c4a7a82f305ba3eaa051c1e5081e1d843d091950012028c08581f3077635ac05143bb802246543d081e5081e1d84051800902161d2caf29354821700344be40a38146042c05181e50776079420787610f42465400481f300f5))) (q (ReplayFast.packedGroup 6 0x169c19783350b461d14009857706361304149835305091306384801500b24afa18dc5bf054a38bc26041ad80264fb42d1866b0af2026408582d327ce06b415582a3063506b600985a727da15e404c810b14f60b4c48d81ad09830ab4152831b825a17da0d6c0130b4e168c2bb81ad15fa0a1415394ab1b2906b62d1874501d60264946938f2bca4a04153831b012a118c26b874c8217169c2d1800f003a005c9408d95054a027414240138aee06b41e985a3171616fc2bc84c10e0a004c39f826b267206c41d385f721fa026409682a503f24e3c04e8cdb02151cfe2fb85a715fa0a94096452f8af216fc3c89281238e3ee400b82d309831c141e9852e826b130404a843f098217dc3c885891be2441c02e9417101604d447887050e7e0f8c75b85f68e7f35b42fb87f10e8a31c49c38918863717dc152831a898313042df82a728064a142c444c18c961e2c0db88b30c9a130454582ab0f2625342a987030dde22cc3c5843f0e7e368cae684c10e6616242de890f22ae5632487d1ad124e135c68c890e929b22cc32684c104f219aa487ccef066922ce3c5843f0e7e573415680a71cce223a3c5c4c10c9a09d421f86810b222c2c416473f898210fc39f843f0bce255239fc2ad014e1e2c2f08793121e253413c852e89831cfc2608201036d130621f864b11661cfc326897b055a06dc62995cd12ca029c487879307261374271847b0e6604f456485fd022a13040268c5f16ad25ee39f9279087e193432582ad014e243c45989652b9a06dc2158c530f260e4c23d84d312f61d9c39485c5027a13924bdc4d30aa613cc48949658f2616944a68725139122ce21f82ad014e192c48788b30b4a2534ae692590caa1a0c2de8531087e49642de82ad25d2244a4a6c2ad014e1e2c32f48b3887e27f4ae6864d0f261f6439f82ad036e314c23d8e348e7f25343268965192619ac3a287930e7e1f6432582ad014e23ac21f890f12f625fc4c3842b055646b44598927242e0cd24c3c64d0fe525ee21f864b055a029c47595cd0282135c2c485bd235a5634abb808e92cb2534325864d080a259429c864b055a029c475843f0c9a253420289650e66243c4bd897f0d7e0f8c9cd497f855a10fc27184d3002e10ac047497b8c960ab405388eb087e1ccc2dd84052b9a050418e84d70b121adc09f958d18f6242a4b2c2ad014e23ac3c98a3b23f2139405c831d01fd253621f864b055a029c47595cd121e1e4c32a85a510de1a0c2de85310c9610fcae682ad014e21bc2de85a514de157c2814927a30e03fa48dc3e31cf9243e2c085870af222ec6d1457b83ce15ea473cf2522ae42c20a2c0610289230e087897e914304ac95c470985624a0474686128d470c7c4f083e68c6f0ac42028284864f33ac6818ce32521077661e84b114c903164a1821a81730c3448d404992760eaa005c04924f2002a058c0530189002e3518111112a1a8c5ba864d0d462dd430a861b0a06228405382ab04f609b413b856b064e314c005883307ae34ec708870915aa02c41bb400b8d462dd430d86370a06563c005814118a60a9c3278615114202e402a81dd08f60dd41be852129050c9e351832716e922565a9894c911f1944506431b811656144cd408b8f22022ca9a947d0d620c6c374408b814e09ec04589ce90af0f4c44046f584ae38fa0e1c07300ee070a098d201238e1e64098859311890c9e32686ed0c9e0c9a376d2790a0518ce07c8502864f09ec91d862f0c9e09b413b82a70c3615ac19382ab002225343198d3b2a7a02e412e8e9700aa215c362837d0a42149c46b84e08c6700444a6837500aa54f41eb88550a8e39c2288c299125a22aa223c047134d0cfe0de92b2864f19341e2861b022a2b8493c8633021e0aac67b85110c9a136c223833f064d18ce1558ae124f20044053861909b6135c22386b7070e37c41a286f51a52140a2dac2371cf50156114805511851616a0191071be2261c891450b8f3a1bb20e0c79d038113ee187891487b3043c0ed8aa681fb0f342994095812a03f41ec9181002249bc91d8b2101921d84599868687b300d400885bf24de079c636892681fb0f6404a91810022029c15880fd04b202cc07c926f03ce48ec264875f0ec20a84924861715fa24b49928ae307cd03f61ec845f012a460400882b110ce03f407c8a5f08f23cc2243d25514ba038a1ecc095052303e42fb40fd8022044402483d8812b00441e78b7508be219c053807700e602541ae813b0ae6243c32d8a5f1a7e258405a80fd1e623cf49f08487189e13ec158840d06f2263207ec011079e2dd404a845f10ce2844064409580222dd4039845f079e029c04a88e700222dd46c683cf08be219c28585b501fa16142fc837106de2eac14880e303ca1a7c741458580222dd46c683cf08be219c28581111dee08cc772897b056103f60088b750b6a363403b83cf08be219c28580a7034a2e7c2c287610c6603f42f5896481fb55348f3888e812b00445ba8d8d00e601dc1e7845f10ce142c053810f12da0b2c07e801d0cb6355c44a85a3012a16d2508c18b0561243e0088b75079e117c43380dd00e6029c16585b511cf360c44a45b582223c5a1ecc5f71ada0f64a9a85b50f221ac437448c787aa2a6a3f0c3cd04ae28423c0c63514d218e40d542cb821e0b2a39dc0110e762d0c2588a188e77) (q (ReplayFast.packedGroup 6 0x52c01a807b18a625b49c740f78102017c00885a5007603dc46d810b02ba01ec4aa804d15a5057602f85a501ee236c08580810be6006c74080110b722b4a085c05f0bee03de040805f0022006c2d2864b01ee1e5434840f7821e004405386d70cbe059c8de80f71ad604dc09e804d0fde072a07bc01b036e0a9c07b408180be0044053801b0b4a02042de85f50dba042c740815d0c9606dc5168b3c82bb1694040805f1c2d042e2de862704021c1a040c05f00361694085814b01022a5446d410b80be042c02f8011014e006c2d289550d221b7436b80810b7e236c50f82a7237a03da09ac3290a65020602f8080818f0044ac786cb0921020600d85a5010225540858b330922031c097c6ed0bed042e008842b0b4a25540538037173e031c2fa85f7021616ec32686510d0623d479840c78022080455f40818022006c2d2814b1d0206dc03e93551c46124203ec4db2ba9017e03e805f018e006cabf810a80bf017c350812e80bf031c03e8135025e004405385a50aca136c08281130102058c8fd85f1056216f40f48259012a017a040c07d026a020409791c1237a004405380c70aca006c26d8aff251e21e40ae41638eea331a0aec01b212d020609a807d0022029c00d81b1037606f48d28073006e17f428080810ed504d6008807d025e1cbc392880704d21cdc06380a7003638ac325888f054e18440968b4d036d04be063807d0217169408a92330cc21a92077d13520ea410c83887c91f75031e36b86dd0bda179403e8011014e006c2d280950216031c23184db234a03e400880a7128e13645fb80ef0562079454d814d04d239ca077c515079d031e231810f002213b42f7938f0562443c14187e709b231c203ec01b029601f42f6809480fb006c0a5807708be01cc59985a500fa178c8ec80a50c9a031c13589a2818f193400d814b0022029c2d280c7247a499409787bf09aa1d5c79e40c78022031c0ed864b014e194443788590c9a1694077875b050a09842d280110036450c6c1854a81df004400d8b330c960a84053865110de2164326814b019a29dc5ab8797247e0cb413c8f30818f192c00880a70ca221bc42c801b107a2ccc2d28149106a24b446c812516ae143453b88a50f2e024491f8279065901f609a801b8dc2169400d85f10b7a516c28391fb000e00440538095018e16dc919832506fe46ac94482b111261a1c150804104b2221c02f807d03ce133c54b8ab0818f1694008801b0dc2196c52f945b0be216ec2de84c9014e06aa03ec011014e017c1c880ee803701f4192831f0dc2169400d80c703b6453c0ae91dd132e058c2fa8a5711c5031e00d92e90dc2001c03e831f061e031c2d285f50b7a07e42dc800b0022029c2818a75120a14b4ac741f9ab9a00449df8b6908f649e448940c78022029c03e868f08b649e400d831b061e0c7c155800b0e1a241c85f401b8022029c063807d0636006c93c868f08b6151c2f185a50f8a1b8426a837505560d7433a85cd0ff61a9c360926502560a9422f8925039a32fc0fc8a70818f1b842d285f50b7a16ec00d831b00221fec93c85470a42244a00dc31b0b4a1b8426a807d064a0c3c18f801103b6031c1a985f5060e043400d865115610d4e0ed8011014e230c0cc8a9e86371a8403e42a588da160a0fcc6471936219203ec2ab0022029c37085a5070e01f433385b70692164c3cb86ef0caa538203ec2ab0dc20e1c0948011014e169456385e300fa354c447407d80fa1ce400582791e7901f62d282ab0dc20e1c0948ac724f2178c0038011014e002c1ae81f90ca2223c3258775198e154ca0c85450a722bfc1a684d500fa117c0a1807701920a9455b8f30854b0d7c8ec407d887e00448d591cf054a1ee455a841b096227ec03e42a590f62dcc51784b11569001e005800683f31b846a98dc30012223a0d6c1d503a2281a0d5c3cf10ce0ac42458bc10a61042e30381aa813316fc2fa805980b20264a0183dd00220ac416c85e90f2648ec281409980b20f8c00983dd0af215dc0fc809910e617a40088387069a0a6c39991e10216139400e800d070e088c88c81f9027e02341e7410b83f221cc1c382230bfa139204cc099054a0a9c14d80130bee1e4402c834d0e66157c5ba409980b20f8c00983dd0b460e1c88386db0cee0a6c39983f480270164085843f013209e400985a70f663b52009c0130af201641f181ad1bce169c13c8412835b042c2f48135812a052a085c05907c6004c2d185790b7e042c15688ad1d2e0a9c32584912502471c00b82d3251e1dcc8fc410b8bee1e442d1810b23f21ba2085c05907c617dc29787910e5204d4152810a826b441ca0b88c48217042c02c83e30bee39fc297410b8bee168c29f91f92681026602c827907ba0f8c00980990bd2004415884c903f215e42bb88730bd2169c2d1810b10ce117c0a58de7026a1ddc7724135802228dc6c78371170628a425d8b80821707e42bc857710e617a400883ec8133168c09a805907ba0f8c73c87910bce14bc00880f90e9e37c473f4059835a026418d8058813315e4009809906a6042c16943538b4e168c335809901ee0a941498285251e4e3cae4431b85260a94153857d0b4e168c14280991d46210c21c40598026168c3a285a70aee4a0400a8265050a004402c41ad835a169c197831b05460dcc8e3431b835a) (ReplayFast.packedGroup 6 0x143401883cb1f2e1664367854f082e47dc7e8882305ae07cc39a883b278e199c9bf91b90eaa2e5c7e4450d8b3609044c74507a0fa16a413784df0e6a4dfc8394501a16a3f34005848920e913f613388f2855b0c54917429f855a3a9203cc29304ba0ac41b9840b081a0a7caae8078855b09f4727418f8f3237a48d882a7135d04ce137803f1789026684f82e92099020e04c803f0105026627e853f010613f4156826f04f2192c4d089fd013204cc0db80352b1e1dca099c08304de09e44d089fd2b9a1e4c3ec864b0a0213f4156850322ae57944178133031e06d4064934e81071e4c13791b5055a020c93c8b608107141c01a82750f260a9c28084fd055a360c9c780c929fa020c59082790e6214541618bcb0a1a21f228ac26f0571141e23584fd0a7e141a286c72104521c8c48d436d86d60db42b345078f260b62280c54509fb13f41378a8a89fb09bc13c8445007e184a260c26f12d5122e15692790915128e4a58b5c8917299c2588c3e8903166c7ea445b98ce0fec0ea8a6485c709bc2a28cc683af075c171926f18010aa60f286b30b8905ee33382a906f25304215854282af00445ba80c782f6031c601926f159a055c25f8c34818f031c0ab8c3524a22b34ad4853f188612fc8c08c0282af116c29a95a9258e49bc0ab8c0288b7116c2588c3a88b70044531415782ae2b3221cc26f001627c215dc33905750e760a18961073a2432217c32f134a228a1fcc9a516d50126053803504d60122040c3f924f209bc040850307b63c5a040c3f9055a029c137808113710fe613783f9085e0e621fcc1db021e0fe496f82ab10f110d63a181f2886709bc217c5ed164d106e1378bc487f30f841ec43db806a1e821ccd2790a0618bc1cc80350d0224a21ccc20124f20c9e3cc82d984de46d4281413190f22aa2096c2a7025a04c215fd2790a8d0ad61938546840b0dd46e141d3855a10fc0e941f5809617720e9c4b517f1055e0088b750022298c177873b03ce31041fc8371040e02ec0e9815102ae219c4968be1220e1bd20e9c1d111f205ee2648c42818f4b1c0f580c70ac6310a063cc350f46031c90c8acc818f31041548a63018e27cc5c740c78efa0f0c33c820480f30d2c03c81ca8183533c094835d018e004405080c10866293a0a2c42b007207a419040c7822a47a2050ce790c7e26b415694cf06ba030460280a107b616942d380c724f2300424e814509ce50748a18bfd0ece405ca7781d3180d031e93c8575055a127443389bd1d2e5072050c2ad0182293ca678e7903ea028475484b1180102860fa8bc513a22f441568a4f02520d745aa868d0142301c37c80c7155a1c2c55e82e302ae278c3e6889a818f07d45e2914328060ab4094854d0ca61e7c063849c8183030400882b502f612c461e417b818205e61b88894828b07d409489d1285a0afc5e28df105b1030693780110992533c1ae8e79056a0e641b88b2f152223f493f88190fa61f040bc817b018203c40a24399988a1e0c0ea926f0c06100440c87d3159e226c0df887117c50ad6509837114c909be2b981f58c9e48ec155827b04ee1924005864d03ea140c44a82b504de0e640638c8487330ebc30d826d0ad62b7a054ca6114b602a451042e3839e075455e42b583ea18bc362915484df2fe40fac2770ae6185430c800b0b0a07d413782b5098a3a046ad42b59c4a06da137d2790c9a15ac327864904ee15cc30a86190016161415680a70c3604ac27e826f10b653143a88399085e24d20fac64f0c92185430c82ad014e07d427e88dd0a4e0ad423a41f58ae6185430c800b0b0a0ab40538efd24f2193c324827704da25d413d82ab0c36002c0fa88d7022a052c1968c530856222423d41f5a7ea21e460481f52269082e0888b7483e707cc1058a3505f20b8c7d444138022029c00e801714fd0fd607c88e480ab219c02a43ed83ee0b9c49c438f83b622fc48540f7803a003407b41d383a62af21c5c2331d110e267ca827316c50d6e0e58181196a0d6a1b4c47508ee15dc5fa435f92d6134c79c40db8716036a118c5d30bae159a0e3c23121bd036e06d81c686a7006c00587690c9635a43048673000218da194c0ed230e067c0f48944864b192c328839686370d14205840d0a790c5e1a2935a860f101454d42df80161e6424091b4854b055c47c426187ce03d485342559e1a3c4c393864d126107e61c4825483770e3c7e241b185e60b6c7b641ab955639320b4c13d0022158c5ba41678856214c629816e82c7551470c415d82d20a12097c60f0e39042e7d882df1fd903de12c891c8103422c0428f1680bf0f84142403f8036169400880a700be00fc139918304ea084c0a58b3304ce0c5c040820115361a248f18a59056221cc924871c81031694040864b28b5020602f801b007e099c8c182730b4a084c18b814b0a2e018459981ff002219d42e68491025e01cc05291fd0542020415889830be20794207920d0ef603dc98c84350216092c356815c821710d4085824b0d5605763f588750da103de00880f7086a042c1b493188217042c5dc84a7147d042e25d84a3147903de008873b26320da45e38bbb094a2902040c01b00be00fc2d28213062e460c0a58b330a2e12440978073014a47f413b82750022029c32885e3111e38d479e8a7709aa499202fc011014e006c02f808101ee))))) (q (q (q (ReplayFast.packedGroup 6 0x13f604180c900360a9215dc1d5057510e61b982a304510bbe177849908710a9623588e4839f12245488af7039e0f341ea83e316222c641528b2e8023004427e4079802201e2053c0a710fd116e008845a80930044024420b8022082a054c011015106b600881ac82cf00440b34353814e00441a94719814e1e02084c0a70211142e053850a8383029c0e044958022125238bc0a7165518de008863681170044045470d80222d12384c0a7169d0fae05383ea8e0f004448446fd80224c4a37cc01119151bbe05389ea811b029c04646e1814e2cb236ec01115811b5e008942e8da700444c146cb814e2c02362c0a715c50fce00883f28d83004442146bd814e213235dc0110ed51ab605389048d3f029c4b74691814e1b4a346c0a713a5123e008848e8d13004438c4483814e120a24ec01109391a1e00886bc8a63029c298432180220c82341c0a712750f5e00883d68cf70044343467780221aea0d4c0a703511836053860c8857004421543a380220e8a0e2c0a7038910a600884288ce7004450542178022085a30fc0a70c3d1996008869e8cc300444e5465f814e20a232ac0a7173d193e0538d288c9b0044a7e4649802234ea0d2c0a70349191e0088baa879300441e4422d802208b2313c0a713ad186e00889788c33029c71e4615814e245a307c0a71389182600889348c0f00445074603802220222fec011144517e60088a708beb00445b043b380220eca2f9c0111d6117be0088a82879f00441e742c780220b1a2ebc0a711d5174e0088c528b8b004465f45b9814e305a2dbc0a7126516ce05388d88b53029c57845a3814e22ea2d0c0a71151167605388968b37029c4434599814e1bf22c9c011251914ae008852a8823029c208458f8022373a2c2c0a70eb1045e05381168b07029c3de4571814e1e1a2b6c01110a515ae00895888acb0044a74455f8022523a2adc011271d15360088d828a97029c33d453d802217e2297c011263914b6053855a89df029c27743ef814e0fba1c8c0a707210276008809c817b004405e4527802228e2290c0111451147e0088a2a804b029c0124517802227d21bbc0a706ed14560088a248a1b0044524450980222852283c01114e514060088a6c89f7004453544f780222942274c0111501130e0088a4e896b004453344898022284a21cc01114b510860088a7887ef004452a43cb8022280a1ddc01114c90e3600889f68717004450e43598022281a195c01113f10aee0088a0485630044521428980222a12132c011150d09860088a26848b0044529421380222802108c011141107e60088a7c83bb004451841d38022292a053c011014d06ee3d98fd083630ebc27b870a82df0a2467241639436091414f41559f8e090c84e41458b4e17c2098c27920f9046e46d8059807e0162088ce65007e044474e838b1ced0446aa3816281af26d40d881ba809f1e6463b402f807201ec02680d712c2046c109857904ce09d49b1804f002210ac62984b504ee09cc01783bb022204c41bc818b09c613946d0851f09fe05bc3b393ee826313f40aa4111807201ec02680d712c2046c109857926c6013c008842b096a00bc08895ab1b410446155807b009a2584008842b070e4bec6d040d78072046c13a936324aa01ec027801118a609dc139802f077636440c980a31672079c098814501ae04443358358828b028c0a2413187760044098411b802209cc01783bb0616064c05181e7023604c627e811c823700bc185819303ce04c413980a3023609dc13a81d3028b028478b4131802210ac25a8039014e29640d485028237167452c8275040100be139802e81af495400884b5026100be0a0810f00720044051802f022a49549b1827701ae1bac93c811119ee26940ee41118dd6004447489c3107d035e08a9255005e0504051813d021e00e41dd801126c6099c15886eb096a01ec10981450af21dbc3b087690b424fbc07a816704c2269408d8716805f04f401c8011005e4d8c13b816918a610ac4298b8516a100be0a083bb00220cac10884b502d23b1c13787790cd636f2004c03f001200dc313400988be035c2fb82a708be014c28b84e3005e035c2de865d066e2ca40518d6b0022314c0048d2f1666163c491883d146e5734ad684f3097a31440cf8879050a099498491cf154634ec2848dd681af138c0178d2f09e60fdc2b6845f0022145c3a5402f88be014c6b5802f04020252017cd2f09e6035c22f80531ad616f428b85f705563a5c2fb89530ff60044631802f124d035e22f80110856014c6b585bd0a2e0e0c19a83752b7a368c16a87fb005f0e7c4844005800a00bc26a8fd0805f09c406b8a1b03f209c40178a1b0b36114c2448417104e1f9415d8111071a07cc6d941118022044421c438d871a0b5c6d9438d8012067c112866520e50aee138802f1436166c20b88270fca20cc1c641f9891241f206bca1b001612047ea803308a6105c41387e501ae1a541c640d780163f540198417104e1f9427d905705ce36ca002c27114360a7c28080d70796002c2408fd50066114c20b881f0fda1ea43fc88310a0e0aec85485b30f9213a482b842109860c3c333831726da00142b893c1050e07e481e45079436002c2298fd50d2a374a15dc00b22ee441c15d9056879709c450d850101ae141c2868fd50b5209bc50d827101ae) (q (ReplayFast.packedGroup 6 0x33da098c00b1e49023e08a808d27d2079c93780f9029a198c06391810992049c04794cf19ee04c478b408d83ce00dc2b6808d2475037e37a8206811b037c09b803703ce1d840f5865500a602320f5d27903d5006691d87610032079c3138891001a02d42aa4485842a1bd223dc08912c10f461e88b83096614821d4c53307510f4693c8b810c362dec29084a509762df40018b8281170f44349808b13361c0437f860d07e9022e005826f0115097e462855310ee097c2b842bb80ee2cea0e1c2bb0385117e1778e04882709bc63b4411879a104216fc00f0825031631782de8173031405c40138b4a004a22cc26f0bb5111e0878b38851f1d7414741618006058221dc57308b1075e1378d2683ab07540eb42a9870a0aa2219c3e50d2110be382885687c349bc2bd434b821e1b020d9c1b306950f6e1378c9287a315cc30e438f855650321aac26f19010cfe1378652867b07b475e433b84de3902193c26f18610bbe16b80c6834b0694105423d847a27720bbc3c102ed0b8e3028ab685b303843c742bb82821f3a147c7690f9506e601b87c683371abc6d14183888e06e20b0c02f098904960b0810d030604920b0c125003605840cd91c3070d066e09281db021e0df42f680dd033227640c1854923921b941414183803605860258094824b02f400d810f089202548e48549024a3412065c43f0195057e0878862824349bc05e89908197262c05ec0cb07c202f4090810f0556218a05ec1610a76048406583e112a60f440b0818512c202f405d88cb07ca174c215802f021e13145e98d5319e102f606581db02c206143e185d312c20a9c05e412182c2032c0c281db02be25842b682a70242157a065c16101961e6493781db0306123c10082d88307032c0afd26f0a061e64937820b021e048431791b5092246ac1c740cb82c2076c02380cb091e0432065c10f135249bc10580470616076c915850300be0a9c065404782c2043c0ed815f0336020c0c18047051e0494095843b0b02370c682428f8336472493783db0a05066e0af810f055649bc10581db2456180469892c5005e014c4a98e2103362934493419b83b61adc27c843b0b02066a0afc2ab070e49bc281862f021e076c14789a9265a18040af833f0926182c1718d5325f633c2147c1610252076c24791c8833b1a048ec416182c20a3c087819d24de140c1ed91aa82c30aec937832704f20f8408782ab070e058415388cb10c610aca8093ca857749bc0ed810f04f2065c3b2950102be0aecae6850308f6356a15dc2012355058608781db02c223520ecc52b03b20aec36e426d88120e5a106c40901c907ae24a82ef02ad039614d895a818f15cc063827701ca09bc0f5800b04f643d433040e581ca07ac137800b0ae608349a086b12a690836072826f067503962b980e48217042c89a40e584f6002c051820d01c9042e423810a841b07ac063800b0ae60834017868504da07ac00586eb146e15cc106820b034a09bc19e815716f639e428f81d500c2548440a87e9094e2e2471f821515ca2bda19ec00b160607ac00586eb0ae6083410581a5018e174c43c81e706aa47f409488ad00a2052401b85b2841b15cc13b81eb067a002c37580c704de0a8c136827d04f6285c87a842f146e369c0f8820d0fc620942198715139910ce3758c6b1c1e10dc8968879226a4f8c74c41eb83d62f9410541eb84de2e5407c820a81cb09bc10340c7841610cc06380e505a2160400581e703d510ce06380e505a219bc166820b04de06940f3820704f609b498781bd1bba446a0f5d1d7234a22aa0d2c1eb0349039607080e5001647a4105442592d218f47a640c78ae6082c0f380c6834b002c3d19160818f082c005866308660d3c105800b084a09bc02881491642038401b85631a662ffc26681bd034a18545fc82ef018d10ce005845f08661d7c8a1445f83ce082a219d11b04151096005819111c108961128206823b3b6408e420b84de082a02ad10700a90b2e21982ca88232ef462d83768773495425b439b893213da167c2cd059e005c68b40a58e5211aa001c0a5000611aa052c003014a1ca40a54003814a000c22f91d90e522cca001c077055609bc93c80a50c5e00643098c3108c2109474b839b02e2076c04085830276012c4b0808d0df6121426888851e6209ac13c861116364c7ca0f902911ce3f9c1dc84b10c0e08dc0018f8a8737118474b842504de2f14317861300ee0aac0528623082220f459991431ab6258c243851b08da11bc1c880a71a8a13448d18377283e0e6a243c26f24f2151c79e441184de2f14926862f0c2601dc93c80a50032050c24381bd0821121e13780c908c225842428f30882316142a388e283fb10942e541f596923e2a0e2c3e1118506a65748602814b02943c98113021e18bc00c81a9038a579404e41a9821e06a415f41c584de3cf20d4c44308de2b22052c26f0c5e194c01f80a5038a00dc0fa40a584de18bc329803f0bd2178c311801913420aac05281fd021e1b842ee8037026e117c09e91d922aa06a424384110dde038407a894110f203ba0fec26f0c5e1ca432941c584de188c3178653003217a405285e304d21cdc0a0831d027204fc0fe846312a6155424281c48e6f18bc4c485dc8e5300fc02545558aaa0232393c00d14b91c8ea3a83b30fbe2c52390c29b040d) (ReplayFast.packedGroup 6 0x256c5eb409f8b8e4a12040c0810836003404295b501510206006802904de17b40548f16809700342ae80810bb9005619f879f0a060a9c232400d854e00a40258953025200348b981db0396022404f8476801b0aac0258953025200a4889804f04de0a141d7835d002a11d423b938b195a15fc2bb8587003a0224171855912c207340f38503001a134c49f80a50a8e1ce439986a7069211a42fc85c50b9a4ffc099899d085104ce137806e814b140c234801b09c10036155804b12a604a400a84750afe15dc17181e7195a11dc0448961003a00a4889804f04de0a1400686b718c61afc97d88b919d20c9454785f4802b012c15580292226013c1378285001a00541e985390e061cf487d813301fd0056155804b12a604a40149113009e09bc142800d07ce2f5c4af82c906920c9405285030f3e079c00a8412814b00a4889804f04de0a141d79279014a02b623d80a6814b17d4137838880970aac0149113009e09bc14280a5015a05741f3870f0c66012c4db88d082bb1304056c0292226013c13782ab050a02941be879908ea561c23b8cad11ea161c00e8089162e1564359835f07cd02960149113009e09bc14283e522e602f4937810f03b6065c6238161014a11d49c5815d13310296014809e80cf02b414f40158112072a006c04f222600a4137828505560a9c685825d036605e41a289ef001a15fc3cb88ad07ce0634a80400d854e342c8898179068a27bc1558029009e09bc142862d08f2003400a808925021a3406c83e6809f013c033818f014a140a0c7c04f061611fc1b4406785fa15dc23c806708f502a615592790d0d013e155804f0152028604281b71d2e06dc7078467031e02820bcc22b1dda08a2054c04f24f20124155841b010a56d43434085805209bc78b404f805209bc155804f24f2020e10086871e2d013e15383b90b4e0a9c0db85bf08fa04b2024c02904de012478b82ab24f20e64050804f09522a82027c399014212a493c8399014205e425684e8809300a41378f31010600dc2e9802900920804ae6801b17e1012693c85030c5e01240418037005e174c014826f1e7a3b9406c804f1e7e225415f8ce30a4608dc4b08ef7115a081402a408380f601342b5927923b2140a024c0bd010100a693c80290092140a014c029006a012403d804d0339012654c8279055600a403980490bc617a4042808124f2000c21f80830c9600fc13a865104d602a441e865d066e22341e8867301ea327c6eb40a9815200a2024c279009102a601a813d026e218415383a30b6501260148085064e0204230896300e60124155841b01523a5c8a140a980522bcc13a8029010a020493c8003010602a439181bf162902a613790b0810b00a44ab8003010a03240144085854e0aea014c029010a1ca46c44085854e021401484e70dd9021615582791b1200a413a808304de49e409280a907ae021424592e516322a4440d8b10815336240149279024a02a413a826f010619249728894815302a413787f31b1200a416b812504ea020c1358855057e06ea054c26f1b1200a400d87f3024a020c0d882bf290d0216228829e805300a4042846b0672104c3cf8220805309bc7578d8905560ce423580bd073a020c1d38d8901520d2c185839d05ae09bca5e8daf0fc620947c5802921c90e9e121845d11f90e766c4846b017a156c0548375061609bc4ca8f951b1211ac05e833901520c2c1558083132623f219cc46b1b1209e40548375061602f42ad8339132a54f219cd279112908860418d89055602f41eb83af064e02a419c826b074e0c348d541d7930205b614f8243143502a605481d7044246ac155808302be09e40b680f506730c9c3c2416d9b120aac0af833904f2088414592890152020c14f8275014a138c0b6862f19d220ba19cc22101521392110c34b1b1105b650d86fd0c12090c20a40a99b120d2c23585951b120aac14591ab02be02a40b686ad0a0505b66c482790d9a020c3249529064e36241c3835d054e09ac74b83ab2a7a232c42440a98b2a3624155815f23560a2c31786310ed218840418d89070e0ce4366835d04de18fc1358279075603d4a94829f14361204110816d280611a424e80a91d56128a0b6c29f143618fc1c3833904de1204110953d02da09fc7cb41af8f320a9c0c791c70d6a00fc374416d853e088480f416189aa012a0aec8d11aa5021e042809c808f0f6c8e08257040d002627183ff0cba12641a482ef05ae461c0768047035e2e840049423094a4d4c340808705d6081a043c2ef0f3e0572023c0ed230e19c409d8143227238440b6848f010e0e743e180250d1233c40b0400987fe03b416b91870ce2197424c834512ba0bbc0d780090b5e011c103825700020a1401a891c808f197416b83ff035e12648c3837d07b6012c02384f4894b029c4538957050912666bc82d7092b056c168449386fa067a247d3db040d121e10984bf09f50aa601b87d084ab082c0f5c08f124506fe8088fbd046e42220c1c2ff146904c674d82771d3644d41778e6b0f66114c74c827d04a9023647d82a880fb07ac03e808d03ce03e4aea8589078a16f4ae68c7b030501f6264807d2baa023c0988405090e0d2c005926f24761d843cf879b127a3cec6c28535037d121e3ae923a83d7023c1a5800b1e6104c68c0808f022a0d2c93781310992))) (q (ReplayFast.packedGroup 6 0x7ea008c01102820bf42bb827501d602d40448bf0816b09d405a40eb85fa15dc039803912c216dc05ac5731e61004604a827504e6230c0398267007215cc37581b912a222bc92e85750af200440838b33146e269405a928f11de0ad40f280f501d60b1a15acb33107a138c2d9892105be2be404840b58ebe19ac9a880f4802309cc13381b912a200e403988af04ea230c2b986cb027a00443af8aff081e03d48584011827a04dc03986cb088609cc13381b912a249742ba809506ae02d4477827308c20ad45b7801112ee20ba15ad1ad192a135c2b08216816b02cc05a82e3042d06e613a80391af2029c15a8949062a06e445885750af21c5c709920f07be15448a142b59af2029c461857309ca138c41e8b3302b6024428d84d3124604ac15a866b2342085a0bcc1790936057217bc2f71aca1b242b7425d864a097425c849f0a11096e12d871c87030a6c14c91d70d6231f21b4c287031d0aa61b49181187d05361be8c2d025205341548f9c86d312d425d815686bf088c22143598baa0eea1a1c0f903c50cfe1188324817b14e43508d090a7e1ce439a8013050a00fc9b180bc8007000c24740df8006037a19dc0030e4108960018224823b000c08e411b8006046a0a2c003028901e6001807882af000c0ab40118006004219cc00307e906b600181ac82d3000c0b4429180060a4204ac00301290c9e0018636864b000c39d432180061be2178c00312f90b9600182f085c7000c36942d580060fca167c0030c2d072600181c88593000c46742c780060c8215fc00307690aee00187f0841f000c10742ab800619ea067c003019d01d60018074854f000c33242a580061eba144c003080d09be00188da84cb000c1e4422d800608b2130c0030685097600185f28453000c2f742218006112210bc003079d081e0019496840b000c16342018006196a0fcc003106d078e0018b408397000c57641bf8006297a0ddc0032b7906de0019550836b000caa641b380062f620d8c0030a7906be001852e8353000c8fd419d800617c20cbc0030bed063e0018206831b000c3d2418780062a920bcc00318190586001842082bb000c1fb413380060d62096c0031835040e00182888203000c13240ef8006098206ec003174d03660018b668193000c56c40a9800631ca052c003179902860018c5c813b000c0fc409b80062e6a043c003161d021600180dc81070d14167407f84f2004a023c00311c9004e009803b008e132401a809b09fa052a023c4c9002600ec01a800f04ea052c8d584e300fe0dfc1ba8335008e4e0203fd1ab041601fc5c5804680ff000ca6980a48027000c264820b011609d41358083010a15142ad809d010e1cc403f80a10f6202a407593f50cf6032400991fa8193082c06280c9190a036484f82fb1f7903661b7836d16e22a72064c3b707f1031600186468153136c0a540a1869602142a2826b0992028405480bf8d420cd2054c0850a8a132413580a1010602a401f80bd80060a92054c003099209d4052c3ff0c8d0286001809d00fe156c398854d041602843d382cd135603ac4f2867a8143000c350837f06ea03ac33d88b705a9021600180850992082c3a2868b0d3a55f4222808304d6022c05080a5040e0e1c09480a90532089411180490906021a054c003251219ea052c0a1010a132410592c1088a020c5e0840b269e4f2c00e859a81430d2c042c0030992082c3a2803f2afa4b04222808304d6022c13a84330f62081c0a584d9020a469448e9339237a4a3c883887908ce383c05f80ee8107020c0c580c92afd020e0018095010209ac264808b04ea081c041854512c6156c2a680c9105a04043988b212a66028426a854b0f4e021434b40a18cba07c451b4085830e1862041c003040e082c222808301ee247433d809d036a4b0a041c00304161d14abe805116421cc44c2854d01921e9c0f986468103000c26488e480bf1d14abe936080930fbc308837680530b840ef40158c7a276c7fb400d85ca19f43ee4003805209bc7988049001a0a9c2738015001a000c0404049801a0054001804905560282027c1bd0a65005600a800d009e000c024833b112a00a41378f3f03c6395a027c30b001a000c00a833b0c5e00a413780d9055609cc05e81a91e490056006862f000600a413782ab017a00543cc80c50bae0e0c2f086db0bce1fdc1f386bd0e4e0a1200ac00d00060aac6d195cd002a4b34584830b0b4e29742df85bb0a62197c00791270ff50056328800d000649e46d195cd017a006c024862f0052005409f8139009e017c1c0859d0226155202fc64f09ba26c4294890a809f003463d859d0ab10056ae6801b251212442de81030a36139427187070a8e22f42798732801b013c889802904de003402f82ab24f2076400a838306ea0a1415383e3079a0d742e285fd0bf2219440c88110fa61fd404184970962141c1098aaf0a19020e041821724961402041c49b15ae2f9c44d8c58802b49e4155801480973f3491a8270802b005400684590d0e021200ac0150095020602481b6809706dc014826f24f20aac04140158b7e00542f48845025a003200ac2a7035e4a04ae68ca6801b00340408049002a012c0db4015801a020402480150c5a06da025c26f2226013c014803f0c960a9c14280810a060aac3cf804b1a164a04282801707ce) (q (ReplayFast.packedGroup 6 0x109c41781330f22023c2d188f1025e063a099c8a103e20b2c07c82450c5611bc0e0854728fe14ca07ec33901f9042e134810081fb065c15285790266085c23182a50af2169c2d28133018e026c8d292a10296108c21380fd07ba0f1c8a88de72b92042caa581a681fb118c213818f13d218ec8a5805903120a3c1f3818d0aa60d4407e4133a34a4a842649181243a48ec1f38af50eba0ea2095c1a9037e197a093c0450a05040e2129134820304740c740f7843609cc08340a988e6026a050c0f7031d02760db826705760a82038c39500c7250497e4053887e014c0cb83c480a7014c09582af00e210fc0319181031e027413481eb06ea449471f81ae813b10fc157805300c646040c7806100e249bc264826903d6024c17283af0ace327c1fe88150fd20f9c21f86b7070e12f404e83450dea06ba04ec567087e318c4f78215049208c413281f9101a02a2031c09d00c601c4157926f0992460441f409d855e10fc02983e1002201c493784c91106063c049806315de095c142800b04a9018e21f81970a9d014e0388567087e02740498063014204042e9842b006e009473680528203028421f809d031e01c42b381970202099c1498e648143018c04e818f00e20abc93784c9087e065c0a080a104d2099c12b8ac503ad018e04e82af099249bc0388063031e024c5778257014310fc08040638142002c04e80710ace10fc0cb8127143608c40818063053e00440ae84532ad5049e21f8071013a063c1348101886e060a050c09d0126063c0388567055e079c937843f032e47a40a5883d1666064c09381291ad604040998269086e2aa41b280a1014904ce21f8c2f1be2429a080c4c9075e2bbc41f80c517da095c93888e306aa0a1207ac9f30135028625982b080e301c404ed181055d01c6157926f087e065c0c7809d0142040403884b90a2d01c6080843f032e0abc04e80f51436024c1b8818f01421e241f480f524de132409983bf013612e41d987e117da0cac1e586ab0dee05840d181a103961b44038886d0c4a1ffc10984852665072e37b83af0cea045419a82b306822014407851882c31aac04983710f120fa44a79521042a204437a87db0c4a121a099d26f099212e41084101887e065c157818f013a0284049878901ea49bc26481d102020f040998371129e085424f84b907661bd4283413381260ef404d83c124de13241c58b15094e095c3f08ed91669040621f819701ea286a064c37115c90286049878901ea49bc2648325035a0dc44a782150202128409980c902c20282099c0930dea072c50d4101a4de1324080813302c30f0450d409d812603d4157926f099201842558325035a018c1b8810102660f0404e84eb02c10276937813309920404559843101e2045404e928b01350cfe049836d0667553c04d432f943600440f2837f0282026c464817b151a1702196c11501350ade1ea809a82f305e406242af887e011a0ebca1b03ae0cfa153c33d1cc20bfc73a41db81260db404d835d0232076c15b819916660abc2d94245820a110c0538e8483e70c2c04d405980b206a2096c3cd0135024e04981f3054e04b20f9c2a7012612cc1224179ab2207ca0aec011087a0b7a049c15d012605e217ecc6f031d05e625584b3098505760498157095a0572049d26f02f220ac049818f03ce132405d8541221e04a44968d0900321c24362801106ea0f9c35d409381f20bf404995e485fb153424685930c9a11ac15282010b4a35320bcc2fd02f10c5679f82431ca50bf6259839a85ef01a404d42e387c6026a16fc771031d03d636180f4856b1a6c04d428d923e2752083c10703f90a0619790f50135060e43381ae81331ddc04c4015802a3f140c1909e843f15d42bf85bf0b86171c2858a3283e70cb40f9809a84370ccc140809a83fb0cd404d407b80a200dc053807a8373163c19241879536065a06ed4c1126d031632e83370137026c10d83d0813706e40fe80c5099203740c384bf1056026a10dd181018907f693780c483f701fc61941f1a36200fcac24053a26a02d402981971ae5077605a8130837312cc06284c90a4e46041e8926f2baa0e3429a84bf03b9023e1ee808a803b003c00e8391011e0522035d103236e086a022c00b1c7e0c9a017c21f008a01aa008c011005d03d62ec833e81b727a40c740d390c21932018c0b5002215cc00a84610832036c008857303e202d421f8f511fe6165c7fb8031082e20843d58823107621449d5867f05ee195c32c8feb0c82190c8fb8d5d109e034c146850e81d746040c740db96da02d604880390ae602d406d82791585036e2258090816b15cc78b40918ae600447e240398ae604dc09e87092115004621f8573002200e40488d6f04e64d8c01f918305ae02d440f87f920fa09d478984d5083e3c0406d8f0e8073004413a803f007215cc79d86cf1e7d02f62308af31ba90246988801080730044988801100724d843478011230635bc41e8039166609d49b080bd04ce01cc0f285b30122231c41a8ddf081e0a8c161803f10be16b407581fd0bf103ae07a8376817b00446ef803926c2460c13a85ad1ade15cc1ec883d01d603348f191fd289221a4947889307d606e405e92c083732b1479240f588e251ca075caf3002235bc01c918316664d842d6818f058e1a3c00040b59c6248dc51a408980e6) (ReplayFast.packedGroup 6 0x32635d818f01564e8471f838700ee07a40768d77200e00fc3958dc328e502ae0c7814106fa067c05586bb291632f44b0829d11a2138a055c29501562582047c0650192023c032809b0186050400581ff2742065c0b7800904d206a20b7c0c3032e01949d0808f0856063c00587a704ae06a2064c42b02820df424a408f801601340ff824d050a10ac032809b0282050c030808f06fa5304168948b067a160411087c305fe08bc0fa408f8186002c02681ff049a0a141d78065013605041ae809300a64e840cb815703ea0bfc0f6872b02de0992032c09b028201340c2803f0326050c0a080651f3a014c04781570136061433a82030186063c02681ff17aa002c1ae809300c20854028815d05260ebc469845b04ca20543f482490192173c1dd81d502ea07bc3db84170bfe1bcc91c41759ebe0b9c81c408f8136061401f80c3031e0504005804d03fe06dc04781a50ee1023e0ff817504d2232411b808f05f206b2047c27105c2023a0bacd47034208dc0ba41b7813601940c2803f0186063c09d804d03fe093435d81a501b6318c99b9472834b01cc469829912c2070c36283e6832707fc1f64185828207fc005806e80cb026c0ff8141001601bc0618387031e04ec0a1800b009a07fc349806501be0a1438682d5052a095c14b80a71082244206fc387041e01dc34986df031e04ec0a0814304d20f9c1c080df075a1da434b84d5028603bead1821680cb030c1c386930dbe00fc0c7813b0282050c005804d01de064c522914505320e044b0818500ca137a0c9c0c3030f036c31940ef8136063c0ff8771050a232443d8257046e114c5c881ad04e1030e0ff81a503ca06dc16b80ef018605041bc8405071e061c0bd88c905464d6c7034187818610141bc8141036e07fc44e40c381de10ac0db82d7034a07fc06185cd046e09040c38a3505fe0b9c0c981c113da406a0e0c1b705ae064c077842b038237b48eb41c185460b0a0c3c5cd0856174c03d82b8818703bc21585d3036e0b5c0f28187006e14b403d856b014606f4061948b012a070411981ca838344d4825908305d21f2484e84d92119061e07781b705ae070451a82f905fe0b9c0c3904b007e077a0c3c42b1436061c1109244838303bc21581b705ae08cc17682db05e618f4138803f08123d647b58a45041a2d62077c1b701de01840ee824105da07020e5c2db0eee00fc80441c1812a286a077c1b703fe05041bc840501de070450d803f113907060ff81e5036e0de42028385081a07040a0804d05f22a3401f81f681df01340d281b7028210140ff81e506f20e1420681c10b9a0a8c19388a7014e072c09d807300ee0b5c07782f905c2023c3a38aeb26f61b5c3ea839f286e154c680846081df06dc2e6840503fe07941bc8385081a07040d280ee83972a3407741c1828201cc03b82d7148a267c9ad91d7228a0a642ba858112c20e8435285850e5a238a0dbc09b07aa2a6c0d9c0530f6506a681f8237200106867fc8237206d017604983b30366129c02e408f811e350a026c1a100c201340ee803500e604ec0d441ad85ce40120d4c82d031649bc241818f0176085a0c4c3fb19ca06b2026c1a100c209e4026818703520dfc0db8237031106de0c3832e835309e4051804d9ad6013421e81ff031e0aac13e87610c7606a40cb82b911be140a0d4c18f087a35ac02682ab034718ec31941a186ba090404a81a11ad610f40268a1b05da026c0d1818f0556096c31c81a70b421f5a0d3c0530181068e0d0827906ba028a0d0c1a10346076c41641a3831620b20d0c09509da0d74049836b01d5064e1518062831309d404d818903ba04c4063843d05710626005827903263a1c07781410311064e13c800b0326255c0a1843d0282029c0d0845f07fe001417c82e11ed906864f383168327002c14f82f905c20bec7308e9123160cf20c4c2f91eb5060e8c0889482c34c3c58a414980ae212a099c2a30141008e099801104f20ebc011879d00a21c42099c3d50f3a0a8c1398e650dce0dec10f822a811300441ea80890212279208cc09b00c60dbc1b08bc909760292011c023024503660c780cda302078a050c0cd01420362077cb6300221a52075c84b0135036625780ee819b02840758514814312cc0c780a123020362050c4b101dd027e7a78f59046a397a047c2371ead022600881e507aa103c07180a3014e042487e817880c704a40f28149025207948a880cd15ba018c8a189410ebe0f1c207406381c200dc00881e50fa2027c03d808904da218435d405780ae02540474057812a015c231405d97d60c8a02dc18f05fa06f49874057807e015c02d828104ea058202dc0571536063c0f8950d007e29a4097857301c20ab402d80a100ba0b3435a813280bb015c08c812e80b70d9c3b84057825e060c156803f14d207c454d818f012a17ac2b9818900ae016c3b8910711e200ec2ef8971230e57943a6405b831e022c2b980a112e200ec142833105aa14dc2b8934103c5015e02e805700b60bf40314189812a11ca0c1c03f025e02541408473245d058601f8a9b025e17ac0b08281023248ba0b0c18f03e25434534857311621dc414280a105aa15c4099c0e104a6187c3a082cc825f02540a5408f88c64694740814b04d204bc04783d50622063c8f18ed8825f03e410b408f807e29a40f885e50bd6)))) (q (q (ReplayFast.packedGroup 6 0x3a45b291a504c50366006808b008600ac54d80c70136024c1b5803f00d607fc04f86e301ae03c4070814f050a38fc01d810f247601140ec815103920fec40c92ed0409035e00a81ff151a09c417f8752813f00540ff8b0705f60442041c34301c501a62be8083136616a41374043805600fc035800d002a07fc06b800b061a0dfc1ba91ab251234745f682572ab60a143b38769055645dc88c84ff00d100ae06c809b013e01ac00680150546024c015804322ee020c9d080f3011603941de83bf08ce383c56840e5802a05b2021c09f0056002c00a81ff1f2900ae03582a301b207fc04f800b297a003400a814701ca0e1c361808b02fe0a7c50d952900564e8c31480430b6208bc07640e5813e0df4071c0531ba50366035809f001607fc18785af061a0054064c375251246ac1518d7909c6056c9c0800117da104417e84d30b92089c750409f80d6003400a82a30126035c04d80c9018e027c8de825709b646941d591b106da425a04fc09b012600540ff86eb06da04c404f8c8505f6055204fc3f907b246941db913702fd01ae07180d9002a063c04f806b010a08048a8920e80d7038c06c809f031e0c6c206809b001a01ac02980ed01ca0de488140e5802a1b1c6e9406b86f601aa04fc0d9031e0c6c071809b001a00540ff809f007e0214546805304e2374c4808752813f03640c7831b01c6026c006801503fe039407682f91ba6027c121840281db00540ff953d1ba5039600680e3013600540ff844e81c703641bf818e81b302b406b800d031e036454d820100c6483a06cc1ff002a028c11c80cc81af02b418c800d03fe4fd2064c0150136291c0988a3505f2286c22b81ff190a369205cc2d70d3606ca022c1e90ab100ce100805704410036006831101c20054019871f0eda10140c78269008a2a240cf948b070e16048d6855922f20a7405c86690f36119c080404580660d1c202818f001a0114006831101360bbc019835d01e20ebc15984050126062440a87fd060a19d40c7834513d20d1c13480e10e3e09e409f8113123a07a43b086350aae0d6c1c98dfd1e61011608b8180806700341888033078e0a8c03192fc806700341888279012600cc8818a890b0215e4064804500ae0672022c43f03fe005447780448193026c177819b0dd60db478b4033831e024c0068311002a09e404d80e10066035c21f805704020db46f383d301b2032407240d9802a07fc10e8dd281af00cc0068311002a03f2019c01508d60034188803309b2448c33393fd002a19d404d818f012609a407883af056610dc70781570f1a035c14c829b116a073420088150ffa0c141b58e790b16078a06bc01503fe01167328dd2806700542358015001a0c4404d80930dd60db489a818f01c200cc14c829b01ca0d3c1a88181008a0f4c064c663031901168c383e70e661372019c01503fe3994a0e866319ad003600680ad0036005423580ad080a09e40068269062600540ff803327420a2c0934033815a10140c7800d062600cc65e81a311a100ce05681ff001a10141348279068a011436c86df031e006c39583131376250c1cb83e703c2140a006c279015a0c2404d800b080a00cc21f800d031e03646e9823505ea035a006c033087e02b4184809b00160054233917701b2374c1218235001900ce05680330191035e7ad82ff1df1032606b80ad0612026c00580d91ba6090c11a80c9001b00540ff800d12023d6206bc0ad0066035a06cc01503fe0a9a06bc00b002a0a32064c91509c500ce1848033032d02b600a814a80e3038401b813d08861eb4028807080670df42d5401580660fc400a40ab880a036c12e404d828209e4051826b006e1f44215818f0e32247200ac015009a00cc00e80aa811f55fc1518acb00c6014c3a4405b80fa011a00ec095006e1f4409e8141021e19146a591b1029a1bac8818183003a15ac0bf805b214e2cda00ec10f026a0f9c0de82fc802b00cc00a826b087a060c0c78e3f04b9005601980ab03fe00cc02680c7002a02141c28121003a1b7c3498331011e3c9200ec015012a013404d803303fe00743da8dd2811f0e140ff8085009a0df4019813b028609a41c0804504b900761be842b092900560ff804d018e026c41e8b33008e079c00e892d002a530406b4015809a026c0ff8014809b04540264055817643b44b085851c1a16da026c04d0066015406c8375012a00cc230813b0286078c0dc95d5221e3b642a0889f015a11b463d4055809a0dfc019838306ea0484019832500a612242538b23031e02ec31d80330016015437a80db05565444792404d811e013404a803303ce248c03b8073107a2ccc071881701b2065405e408f8066078a026c04d012a00cc0ff808f00ca02ae192805309661222047c04d0066217c134808f031e3b640dc408fa4de217c16b858b00a6069c0e7406583ce0cdc3cd858b0d3220f407181f11a9605e401e888a809b2254019c0950066031c055403385ae01940478db30fc6209489a8033009a270478a40c393d2140a055c04d00ca3c5c047c0c3011e024c1b5809b13fe069a047c0c300ca024c030843f03ba0dac3d9406580ca0e0c02995de80cb030c0c78143009a07fc032808f00ee01cc055838727420d240648295114e16e2064c065018607fc026808f01560e1c0a081430d76032447f894529a5) (q (ReplayFast.packedGroup 6 0x99429980498de246ba021c27304f2006400a82d70082138c249818f05164e8406140198032062c00c840b08d604ec069800d08d60044772401988d605040c781430276066403b8019090602ec021401988d604ec0a1804901a611ac09d8143031e004438680a702820054004828505aa0a5414b825711fe210400c808b1221006600888c901260064017404988d6005416b804b01b6010c006846b002a0b5c02580db04d20ebc03b813b012605041ae8189102a1ff402a867506060acc024837d01bd0126006835d01260ebc0c488150ffa19d418182b3031e0b5c1c380ff266e4ab4027876f0d7202cc0f4869d00921a5c267847680ab09e403b8143031e050400882d709c60ca4020404b84f205040a18199031e291414c899f034a25840e186c507ce1ccc272402d801a00b450d4041801a093a016c29f1f2e08f420b402baa7a0a7c016802a806b024c16b83bf077a081c2b28abb0dea26fa012c18f04ae0eac3b482fc80330ec41de82c8802b026c00a837f00320e0c2b38053031e024c192814106ea0c2c1ae8035004a05740908b05091203ec40a8803094e2c8c37a95111622047c0254025813600541bf8019006a04ec0a1838300a6063c0a0830b00ee01cc386802501a2010413581650096015471f804300fe017202ac18f0532120c03f8b148097286c24091f704e1010604d801506fe006409d8143031e0c2c01a870d00ee01cc012838300a6050414281c504ae0a5407388ff008202fc58a4041801a286c240804a806b0e0c192837f0286014c049814106ea0d741d78ce5102a200c01a80ab160a08548a282bd164900d61bf803501b606e201ac37f031e0dd4883807300ee01540dc40198136045404d810d003100be0068fd48033005404d838300a60c8400c801501360e0c02991ab25120dd4185807f04d609e40c782871572119c88382a100561da40b04019801a026c0c780150706159c1858019063e05aa00cc28504b200640f1402b801a286c14f802f1f2d00660f380410b35005604d837f0136005400c802b0706014c1858141031e00d41358051801a3b9201dcd1d066900d604d830b06ea0a1471f8035008601fc01d4043a4de085a01dce3f01360c2ca5e8043061e00ec02e888102ca19b2021c00d1c7e52f404d83350b5e0b1402e9381009500ae1ba8051220e10e4230815c8033003404d838300a60c2c184831d063e1aa200ac32d01360c2c00a80791f29005604d802b06e6103420582a30616005400c830f0d42010c796851d1f29010e00a809b06160a14015855b08723e52015c09b002a006418786a1005500ee0068271244a3eaa015c00d0616264c0a391ab074a11ac006870b1fa9006600c802786fe026a00cc09b002a063c18585af01920cd200ac09b06160c2418e831f04f200540068e46802b0c2c0068ebf1dce3b4c7718d7b1dbd003600682ef0029003604d8015001600340ff827b01720a0200ac0270032003400a803f0131005601380190086005413c806904fe00ea00ac043002a07fca5e83c50056009c00c800d002a04c416d8e4a8087009c00c800d010601ac13c80690086286a035c019002a07fc0d5402b864a12cc03640278136045405680198032026c1c1802680530e0c04d40278366006600c800d002a07fc037802b06960a14013801b0052019c11a859f05260b7c8a891c6804f00ac072802905c207fc16b834b050a080c0068015021e0f1403582a315360de4013406b81ca0b8401481ff050a080c16b800d002a024c0c7833107620ef43b882570d260b240358e8e80df01bc04f8405031e0b5c092813f0272031c07080f901b1038637186db080a0a6419d866918fa166408d40c7827204fc202812505ae063c134800d070e04ac2ba80c709920f9c027822301ae1442027c3e7255a277c02740c7832e10141c3818f04d2038414c833b00b20d3406340e1801a00544f48c63255a02dc141409f813e01bc00c827909b6038204fc1ff0b5e00640378405031e09e4006801501c6478c0e380e1013e0a64883869f0ab1038e0378139027e0064202818f04f20b5c00a81ff070e071c47b835f013f00540ff825080df027c00d806e813f006404f8675001a005494491ab01c61a4c8f180e9041e0ce2074c405031e024c1d782d706ba003400a85330de21da4278910708ce163413240e3802a09a400c809f251209e4202818f05ae00341c3815f051604a4956833b069a27842b480e1802a0c5206cc9e9042d016e2028129255a0cec112834d0c1e1a8a00cc0d90272016c00a81e3003206e206cc0d9003601bc04d838300a6320a037c00d03fe01ba06cc015078a11ac190402b801a4e9c015801b0486350a06bc1130d05031e1448c7c813f003400a81ff1c36090c0be4043847e010a041c0150482090c0984027804e01ac2da8e8e80d7003443582432011009e0c780271b8608aa034c015053e0bb4098404385c2412a01dc00d226a0bb416d90508057003400a829f05f20b8472e4029801a0bec014400d8086026c015803f00d6003400a81ff010600ec10080690526021c2df80c5021e2d94708805915b623b2034c02b010600ec0cb8043013600fc00681ff013e035c0a7834b0d7500ee021802b00d6003454d80d900d200ac006806b0086031c0ff87710526026c01f8015018a015c0f8803b0336) (ReplayFast.packedGroup 6 0x4c2f5815b1af2041400085a901f5007e1be889c803309cc0098017000609e400d802c802f000c0098017251246ac00c82cf036a0b1a00cc01b07fe021c100801b004a35e40274017800632dc094889103b2004c00d836904e609e40208079075e0acc1ae809304c220543fe802101c22d1c116400380524a248d580170026006c0fe806906d200ec0018081004a0bdc3b38b132479005e1ae8093075e062440c880f05c607cc0098269025a0da4100801b09c612f400c81d9002e026426382050452056406f82bf03a5005e00d82010032063427184e500d20da45ab80170192085a00bc33b2296154c00b821880334a240f38ab312063532009c5730026007c00c8a9b00460d0a00fc46b003e004c05a802b0266018c066836f06c20ac4052918109762f22015c02b08d6004400982b701d900ae009802b003e11ac01880b500720334008806301c602cc58f82dd00be08ec03040398026007c044814a805704cc009401f8ae60062009c01f0ae60014375809b2306026c00f8573000a1bac33a8013068600e401580ed0086119c08891e3220d00e604d8573000a00e4235409b803e15cc002814b016a00ac080401f8ae6007a01ac035014100ee01d809a8113022404d401d85ae0072032c065013503f616b80fc80e30b5c0384115850e0b5c08c406385ae0a1c031408f85ae023a04ec09d0141044e16b812a821b069c04d40dd85ae0372084c2d70869041616b94d2810b0a1c042408785ae021a080c9ff013503fe98780a081f70b5c12f40c18182026a079c511014103b6084809a81d31c3405040e785ae0b62072c0a105ae0cc2071c2d715cd000600080a081c327a405040df82ee026a06dc2870bf5036616b81c881ab0b5c0bf40d3886e0282068c2d70a65033e050892b0135032e16b80fe819338fc050400d801a3b5a063c2d70a85030e16b920e817f0b5c73c40bd85ae48ba05dc2d706c502e66f980a0816f00342c840b3850e4d6a057c00d088102b614388c081570b5c9cd40a78b42026a04fc81701350266ad880a0812306ec04d4083a55a0282040c0a12ab6026a03fc00d281101f616b8de680f30b5c9d0407791020282039c2a1014101be05b80a080db02cc050406b863a026a034c375013501860068fb480bf00347c9405d801a3f0a02dc00d1f7501560068fc480a30034180404f85ae0b4a025c63b0141011e11180a080870c6404d4021801a0c0a00fc01f0022010a00fc043003e005404d8013000a04241ec802f2a66005404d8093008e008410483c1085a2c32023c093083a2c52021c005067e007e0068005012211aa009c46b000a02d4009809b003e00ae049836b0685007e009809b08d6001405a801586da024a009c115000a11ac0c78269029202d4009809303c60dc40d84013925601cc49181e7102e02f2002c00d002a0b5c00c802b002210ac0a0800500a60df41c280850882032c34080130012022ca6083311661004e006805306fa00442209107070a061a002c0050316006400280150126004c1df81fb04c9004e006801902ae00ac049878d000a04840b881410022018400a835d07fa20543f487fd04961744009800904e219d428980d50605004e0068019000a00ac090806106ba20543f48247042a49bc02140058056004400f8405000a004c0284005803200ac00f8379070a10140a081430022018400a82d70552011c0bd88c910f601d41e18004808f00ac0a08011113a005200fc02b002a011c00f808b0d26012200fc0470056063c00c81410856004400a82d7003e0024027804b0f4d013e21780af005d007e006802b002a0b5c1c3835d012600640ab804709920764a9088150fd2063c030804f0e4a1cbc00f80ab01b6092c2ea81ae809f00ac0238279002200540a08b470081011e006802b0032004400a82d719ee011c7ea837d05ae063c09d814300921b7c1c08186809300440a08279005b0df40164047801a006400a82d719ee00ac0088fd5001a00ac00a82d7070e00640ab80930f1a0d7467b83fd102a1fa4132818f027601841348047009e08541238320808f00340ab80930f1a0d741fe88150ffa0b5c15993a10606036c33c81ae805700ac00c8046808b12ec33b402b899600ac0a38019005649bc022837d0215011600a82d702be00aa021c0c3031d00b616b84e3033e0102015c043005a00ac1e28019002a0b5c13a91850aee044c082818f008a01f4133804900d20df408040498226017c63d8f30805700344c9800d00b6010c00c801505ae00ac04580488057006400a82d7031e01a41438055009602bc015405b805a006403e402d805a005416b91ab00b60abc0c782670032005402e837d023901760ab82d700d24ce4057805c80d3055c67b805d9436033c44a84bb06b1016e0f393350515012e0c7801305d500b60068043297a2ae44c992892356006400a804b00aa00b401280ae80ab004c16f404b801a006400a82d7009333dc7ea4043801a0ebc00c801505ae0d74049818f031209a440a87fd008603c409c810502260c0402281e90566012403e881d02390126089868301020f9a021c00d06ba0ebc04981891026217440a87fd031e09cc00c801505ae264c0ab80430cea0c0c159804b0d2626ec468804904c9012e33a8157251246ac1ae83af01260624409885d04d2063c1c3805b0d3a))) (q (ReplayFast.packedGroup 5 0x2ccc005957f13ca2b2c047813303ca02cc4e3877f106a0112006c001001210ac2e9805302ae065c0028003027a00dc09b810f02d201ec038856b23fa002c565808f138e059c3bf84bb113219da005c2ef001500260048001032d00260298001000600141778009001702fc02a4009800600148d2800122a2023c09981e5015a3992002c32d0009001e466805c800b000c00480c5056a000c0048001014600040018005000d00260048003025d002615b80050006000407580078416014c0608054800b000c00084c901ea49bc0498005018a00fc03280530182099402e805b078201d2002c001052209a413d80f506d2000c491800101a6079c07a80cf0296027c05c80af00aa533c37591b10f3600f405340038016001401f8001032e0e3c04880030022050402480088007002c0028001071e0da40018c5725120272001c00b000a00040cb837d071e0494048803f0442000c045871b000e030c0338455183e00ba003c01f0121000e001800b000a00040cb837d071e042a001c00100160a4400240018026000402b8007000602248c080b50266018c066836f06c204541584003802600fc00680030002004c05e8033000e04cc00b80630a49005e003800d0006000400980bd00660f1c13c807d1071003600080130066003400381e5058224bc40080f6801b0004003801300ae0adc06287bb0289001e00980950026000402b8007059e000c05e8267036a0da44978072800f000c009800100ae15cc00a805480070ccc000c007028200340008013000e004400d800306f22272006c4050001001e00083070026000400381f31832003c20682f118ae006c36a8b5a800f001c0018013037e004c2b9801b069600042028133050a053c205818b0272036c5c58bd72302151c0b9400780060004202801300360ffc100840b06f2031a001c0270003004c04a8001021e004c00180010ae6001c0068017003209ac1b4801b0876315c06480d9005d006600680130036000c003843b06d2000462b857301ca00ba00bc0130006000462b857306960b7a006c029000f00041a58573002600040018007027e32dc62b8369027203a400b801b050a053c065866b006a003200bc369008e110a003c32d0001000e000810f0002000c13c80130db60ebc078835d00d6024c0c488150ffa014415985eb18ae001c1a98369027e012c26b80ee800f17ac2f286db09de19a42d4809680070ebc00080f106ba01ac0098093031220543fe805105660da413480ab027e044c09c85750006020c036806f0885000e1b4805901e6011c06b80968003004c0928013000e004c00d801700321b8c00183ff010a) (q (ReplayFast.packedGroup 4 0x441398003000e09d4000808b153609940548093077e3c2a003c00504e6004400180010d22001c005800d00a60054abf813316be018c00480bb06de1c4a006c08b1536024c1b580d52a5222542c58b788017169c01f82210576306405e8959020e003c4b34007800a09cc0018001000e028c086400982c62252003c005002202a2002c00300020014004800700160034264879b03ce49bc0c8918103e246940a58c1f06d225cc07380d100ee14dc0a9400d8016000400480050006003454d889501fa008a005c009000a000c000842b001609a4009829109921e6c93781912302352c0f880dd0ec60da403981bd01a1004e00080090006003444a80950045003600280030002024c177889506d60152003c00901f2001c03f400b800200141778009153605741b4808b0856174c00181f1088e0034026800b012a0394617400d907a03fc08440078012000c00081f1001a001c01b80950ad602ba006c08d0f3a02c405b4007800a000c003803f089a040a003c09300060004002800706d62252005c009000a000400e4009800200240068197000a000c005919504f2023c09980630166048a005c00100a60014001800a801b014c0008197000a000c00680a307b202fc049805d00b60ef403a400d8002014c0ab8009032e0014001800d107a) (ReplayFast.packedGroup 1 0x2000c002801104e609dc13a80070d22002400580a3032e024c78583bd00ea426a005c0050022000c1994009800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37708 : (runProg 6 (evenMask 217) (s37708,get4 s37708 0) p37708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h40 h76 h84 h86 h88 h98 h104 h106 h108
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u37 := (R u40 (R u38 (R u34 Z1925 34) 38) 40)
  have u46 := (R u40 (R u38 (R u34 Z1935 34) 38) 40)
  have u54 := (R u40 (R u38 (R u34 Z1936 34) 38) 40)
  have u6 := (R u40 (R u38 (R u34 Z1937 34) 38) 40)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37708 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R Z7305 u54 54),(R u1 Z4 1)⟩,⟨Z878,Z4760,Z878,Z878⟩,⟨(R Z1630 u24 24),Z5713,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6619 u37 37),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R Z7652 u37 37),(R u65 Z225 65)⟩,⟨(R u86 Z1121 86),Z4899,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u40 Z1983 40),Z5911,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2990 u42 42),(R Z6774 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4206 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1309,(R Z5234 u84 84),Z1309,Z1309⟩,⟨Z2241,Z6103,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z6959 u6 6),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,Z4502,Z703,Z703⟩,⟨Z1433,Z5538,Z1433,Z1433⟩,⟨(R u113 Z2531 113),Z6292,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R Z7143 u54 54),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7349 u46 46),(R u65 Z30 65)⟩,⟨Z941,Z4803,Z941,Z941⟩,⟨(R Z1789 u33 33),Z5751,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2806,(R (R Z6674 u46 46) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3998,(R Z7697 u37 37),(R u15 Z308 15)⟩,⟨Z1181,Z5109,Z1181,Z1181⟩,⟨(R u40 Z2037 40),Z5994,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z3010 106),(R Z6835 u46 46),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4326,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1328,(R Z5267 u84 84),Z1328,Z1328⟩,⟨Z2329,(R Z6154 u46 46),Z2329,Z2329⟩,⟨Z3208,(R (R Z6987 u6 6) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z726 15),Z4565,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1492,Z5582,Z1492,Z1492⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6436 u46 46),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3299 127),Z7187,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3739,(R Z7488 u54 54),(R Z87 u98 98)⟩,⟨Z985,Z4835,Z985,Z985⟩,⟨(R u40 (R u34 Z1819 34) 40),Z5786,(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,⟨(R u40 Z2865 40),(R Z6711 u54 54),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4042,(R Z7729 u46 46),(R (R Z374 u6 6) u24 24)⟩,⟨Z1264,Z5144,Z1264,Z1264⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6035 u6 6),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨Z3068,(R Z6885 u6 6),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z605 76),Z4384,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1364,(R Z5305 u84 84),Z1364,Z1364⟩,⟨(R u106 Z2387 106),Z6199,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3226,(R (R Z7036 u6 6) u54 54),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z750 79),Z4648,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1516,Z5640,Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R Z6487 u54 54),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,(R Z7234 u46 46),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R Z7611 u37 37),Z141⟩,⟨(R u86 Z1059 86),Z4864,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5855,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2940 113),(R Z6746 u54 54),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4152,(R (R Z7817 u37 37) u54 54),(R u65 Z440 65)⟩,⟨Z1293,Z5180,Z1293,Z1293⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6082 u6 6) u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3112,(R (R Z6913 u6 6) u46 46),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z647 79),Z4450,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1396,Z5484,Z1396,Z1396⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6227 u54 54),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3250 127),Z7095,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4714,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u86 Z1543 86),Z5669,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2678,Z6580,Z2678,Z2678⟩,⟨Z3493,(R Z7266 u37 37),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3591,Z7329,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z887 u22 22),Z4767,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u88 Z1647 88),Z5727,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2739 113),(R Z6626 u37 37),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R Z7664 u37 37),(R u65 Z233 65)⟩,⟨Z1141,(R Z5059 u84 84),Z1141,Z1141⟩,⟨Z2022,(R Z5956 u6 6),Z2022,Z2022⟩,⟨Z2995,Z6778,Z2995,Z2995⟩⟩,⟨⟨(R u106 Z495 106),(R Z4232 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1315,(R Z5243 u84 84),Z1315,Z1315⟩,⟨Z2259,Z6118,Z2259,Z2259⟩,⟨(R u127 Z3163 127),(R Z6970 u6 6),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z709,Z4512,Z709,Z709⟩,⟨Z1447,Z5543,Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z6402,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R Z7166 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R (R Z7375 u37 37) u54 54),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z4815,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1799,Z5765,Z1799,Z1799⟩,⟨(R u63 Z2826 63),(R Z6680 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4010,(R Z7703 u54 54),(R u15 Z320 15)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5114,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6008,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u63 Z3024 63),(R Z6851 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4346,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1333,(R Z5273 u84 84),Z1333,Z1333⟩,⟨Z2339,(R Z6163 u54 54),Z2339,Z2339⟩,⟨Z3213,(R (R Z7001 u6 6) u37 37),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z732 15),Z4574,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1496,Z5586,Z1496,Z1496⟩,⟨(R u113 Z2572 113),Z6450,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z7215,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R Z7573 u108 108),(R u1 Z103 1)⟩,⟨(R Z995 u24 24),Z4841,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z1824 40),Z5824,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u88 Z2889 88),(R Z6715 u6 6),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4122 u84 84),(R (R Z7774 u37 37) u54 54),(R u88 Z391 88)⟩,⟨Z1273,Z5152,Z1273,Z1273⟩,⟨(R u106 Z2112 106),(R Z6050 u6 6),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3086,(R Z6895 u6 6),Z3086,Z3086⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4406,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1371,(R Z5310 u84 84),Z1371,Z1371⟩,⟨Z2401,Z6210,Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z7042,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4684,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1529,Z5648,Z1529,Z1529⟩,⟨(R u113 Z2636 113),Z6498,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z7239,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z164,Z3849,(R Z7626 u108 108),Z164⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4877,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5859,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2952 113),Z6751,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,(R Z7852 u54 54),(R u65 Z449 65)⟩,⟨Z1297,Z5189,Z1297,Z1297⟩,⟨Z2191,(R (R Z6087 u6 6) u46 46),Z2191,Z2191⟩,⟨(R Z3120 u108 108),(R Z6919 u6 6),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1403,Z5509,Z1403,Z1403⟩,⟨(R u49 Z2509 49),Z6244,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R Z7102 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4722,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5684,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2685,Z6590,Z2685,Z2685⟩,⟨Z3510,(R Z7284 u108 108),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z7335 u37 37),(R u65 Z22 65)⟩,⟨(R u86 Z908 86),(R Z4773 u84 84),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5731,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6662,Z2750,Z2750⟩⟩,⟨⟨Z244,Z3883,(R (R Z7680 u54 54) u108 108),Z244⟩,⟨(R Z1154 u24 24),(R Z5063 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),Z5964,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3002,(R Z6816 u54 54),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z499 76),(R Z4242 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1320,(R Z5248 u84 84),Z1320,Z1320⟩,⟨(R (R Z2268 u12 12) u42 42),Z6128,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3175,(R (R Z6977 u6 6) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z716,Z4534,Z716,Z716⟩,⟨Z1470,Z5550,Z1470,Z1470⟩,⟨(R u113 Z2539 113),Z6416,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3291 127),Z7173,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3697,(R Z7395 u54 54),(R u34 (R u1 Z44 1) 34)⟩,⟨Z969,Z4821,Z969,Z969⟩,⟨Z1809,Z5778,Z1809,Z1809⟩,⟨(R u127 Z2841 127),(R Z6686 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4026,(R (R Z7710 u37 37) u54 54),(R u79 Z335 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5128,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6022 u54 54),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u127 Z3049 127),(R Z6875 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4358,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1337,(R Z5288 u84 84),Z1337,Z1337⟩,⟨Z2345,Z6172,Z2345,Z2345⟩,⟨Z3217,(R (R (R Z7014 u6 6) u37 37) u54 54),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),Z4584,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1501,Z5606,Z1501,Z1501⟩,⟨Z2594,Z6472,Z2594,Z2594⟩,⟨Z3325,(R Z7222 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R Z7583 u108 108),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),Z4851,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R u34 Z1831 34) 40),Z5829,(R u40 (R u34 Z1831 34) 40),(R u40 (R u34 Z1831 34) 40)⟩,⟨(R u88 Z2903 88),(R (R Z6723 u6 6) u37 37),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z406,Z4134,(R Z7794 u54 54),Z406⟩,⟨Z1285,Z5156,Z1285,Z1285⟩,⟨(R u106 Z2119 106),(R Z6058 u6 6),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3093,(R Z6901 u6 6),Z3093,Z3093⟩⟩,⟨⟨Z618,Z4420,Z618,Z618⟩,⟨Z1382,Z5420,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6216 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7051 u54 54),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4694,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u86 Z1534 86),Z5653,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2660,Z6512,Z2660,Z2660⟩,⟨Z3454,(R Z7244 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z174,Z3860,Z7634,Z174⟩,⟨(R u86 Z1112 86),Z4881,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1913,Z5865,Z1913,Z1913⟩,⟨(R u113 Z2958 113),(R Z6760 u46 46),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z4180,Z459,Z459⟩,⟨Z1301,(R Z5222 u84 84),Z1301,Z1301⟩,⟨Z2215,(R Z6092 u6 6),Z2215,Z2215⟩,⟨Z3124,(R (R Z6927 u6 6) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z671,Z4468,Z671,Z671⟩,⟨Z1412,Z5521,Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R Z6264 u37 37),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),Z7107,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4730,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5698,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2695 u84 84),Z6598,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3524,(R Z7289 u46 46),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7341 u54 54),(R u65 Z26 65)⟩,⟨Z923,(R Z4781 u84 84),Z923,Z923⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R u86 Z2792 86),(R Z6667 u54 54),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u86 Z287 86),Z3990,(R Z7684 u46 46),(R u86 Z287 86)⟩,⟨(R u88 Z1161 88),Z5102,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5980,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3006,Z6826,Z3006,Z3006⟩⟩,⟨⟨(R u106 Z504 106),Z4314,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1324,(R Z5258 u84 84),Z1324,Z1324⟩,⟨(R (R Z2319 u37 37) u46 46),Z6146,(R (R Z2319 u37 37) u46 46),(R (R Z2319 u37 37) u46 46)⟩,⟨(R Z3200 u46 46),(R Z6981 u6 6),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z720,Z4544,Z720,Z720⟩,⟨Z1481,Z5577,Z1481,Z1481⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6430 u108 108),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3295 127),(R Z7183 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,(R Z7421 u54 54),(R u65 Z64 65)⟩,⟨Z978,Z4825,Z978,Z978⟩,⟨Z1814,Z5782,Z1814,Z1814⟩,⟨(R u127 Z2850 127),(R Z6702 u54 54),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4034,(R Z7724 u108 108),(R u79 Z344 79)⟩,⟨Z1248,Z5136,Z1248,Z1248⟩,⟨(R u40 Z2049 40),(R Z6030 u6 6),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3057 127),(R Z6881 u54 54),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4366,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1341,(R Z5301 u84 84),Z1341,Z1341⟩,⟨(R u106 Z2380 106),Z6188,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3222,(R (R Z7028 u6 6) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z746 79),Z4636,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1507,Z5628,Z1507,Z1507⟩,⟨(R u113 Z2621 113),(R Z6479 u46 46),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,Z7226,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z7587,(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),Z4858,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 Z1835 40),Z5834,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2917 49),Z6731,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4142,(R (R Z7809 u37 37) u108 108),(R u1 Z420 1)⟩,⟨Z1289,Z5169,Z1289,Z1289⟩,⟨(R u106 Z2172 106),(R (R Z6072 u6 6) u37 37),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3101,(R Z6908 u6 6),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z622 15),Z4430,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1392,Z5463,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6222,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),Z7065,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4706,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1539,Z5660,Z1539,Z1539⟩,⟨Z2667,Z6522,Z2667,Z2667⟩,⟨Z3462,(R Z7257 u37 37),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3866,(R Z7639 u46 46),(R u76 Z185 76)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4891,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z1920 u102 102),Z5872,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2978,Z6764,Z2978,Z2978⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4188,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1305,(R Z5227 u84 84),Z1305,Z1305⟩,⟨(R Z2236 u108 108),(R Z6098 u6 6),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6931 u6 6),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),Z4482,(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨(R u76 Z1426 76),Z5531,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2527 113),Z6283,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),Z7125,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4755,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1606,Z5707,Z1606,Z1606⟩,⟨(R Z2699 u84 84),(R (R Z6612 u37 37) u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3553,Z7294,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7320,(R u1 Z5 1)⟩,⟨Z879,Z4763,Z879,Z879⟩,⟨(R Z1631 u24 24),Z5714,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6620 u37 37),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,Z7657,(R u65 Z226 65)⟩,⟨(R u86 Z1122 86),Z4900,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2015,Z5943,Z2015,Z2015⟩,⟨(R Z2991 u42 42),(R Z6775 u46 46),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4210 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1310,(R Z5236 u84 84),Z1310,Z1310⟩,⟨Z2247,Z6104,Z2247,Z2247⟩,⟨(R u127 Z3153 127),(R Z6960 u6 6),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z706,Z4506,Z706,Z706⟩,⟨(R u76 Z1436 76),Z5539,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2532 113),Z6314,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R (R Z7147 u37 37) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,Z7350,(R u65 Z32 65)⟩,⟨Z960,Z4805,Z960,Z960⟩,⟨Z1796,Z5752,Z1796,Z1796⟩,⟨(R u63 Z2811 63),(R (R Z6675 u46 46) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4002,Z7699,(R u15 Z309 15)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5111,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 Z2038 40),Z5996,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z3011 106),Z6836,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z536 u12 12),Z4330,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1329,(R Z5269 u84 84),Z1329,Z1329⟩,⟨Z2330,(R Z6155 u46 46),Z2330,Z2330⟩,⟨Z3209,(R Z6989 u6 6),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z727 15),Z4568,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1493,Z5583,Z1493,Z1493⟩,⟨(R u113 Z2568 113),Z6438,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),Z7190,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7567,Z88⟩,⟨Z986,Z4836,Z986,Z986⟩,⟨(R u34 Z1820 34),Z5787,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u40 Z2876 40),(R Z6712 u54 54),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u88 Z382 88),Z4044,(R Z7730 u54 54),(R u88 Z382 88)⟩,⟨Z1265,Z5145,Z1265,Z1265⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6036 u6 6),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z3071,(R Z6889 u6 6),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z608 76),Z4392,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1366,(R Z5307 u84 84),Z1366,Z1366⟩,⟨Z2390,Z6200,Z2390,Z2390⟩,⟨Z3227,Z7037,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z751 79),Z4676,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1519,Z5641,Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R Z6488 u54 54),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z7235,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z160,Z3832,Z7622,Z160⟩,⟨Z1063,Z4865,Z1063,Z1063⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5856,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2943 113),Z6747,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4158,(R Z7842 u54 54),(R u65 Z441 65)⟩,⟨Z1294,Z5181,Z1294,Z1294⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z6083 u6 6) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3115,(R Z6914 u6 6),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z648 79),Z4452,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1398,Z5497,Z1398,Z1398⟩,⟨(R Z2503 u108 108),(R Z6228 u54 54),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3251 127),Z7096,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4716,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u86 Z1544 86),Z5670,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2679,(R Z6583 u108 108),Z2679,Z2679⟩,⟨Z3495,(R (R Z7267 u37 37) u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R Z7330 u54 54),(R u65 Z19 65)⟩,⟨Z888,(R Z4770 u84 84),Z888,Z888⟩,⟨(R u88 Z1649 88),Z5728,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2743 113),(R Z6628 u37 37),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R (R Z7665 u37 37) u54 54),(R u65 Z237 65)⟩,⟨Z1142,(R Z5060 u84 84),Z1142,Z1142⟩,⟨(R Z2024 u104 104),Z5958,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z2997 106),Z6782,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4234 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1316,(R Z5245 u84 84),Z1316,Z1316⟩,⟨(R Z2263 u42 42),Z6120,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3164 127),(R Z6971 u6 6),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,Z4514,Z712,Z712⟩,⟨Z1452,Z5545,Z1452,Z1452⟩,⟨(R u113 Z2536 113),Z6406,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R Z7170 u54 54),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R Z7389 u108 108),(R u1 Z38 1)⟩,⟨(R Z965 u84 84),Z4816,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1800,Z5766,Z1800,Z1800⟩,⟨(R u127 Z2834 127),(R (R Z6682 u54 54) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4012,(R Z7706 u37 37),(R u79 Z328 79)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5116,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z6011 u108 108),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u63 Z3025 63),Z6853,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4350,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1334,(R Z5274 u84 84),Z1334,Z1334⟩,⟨Z2342,(R Z6164 u54 54),Z2342,Z2342⟩,⟨Z3214,(R Z7008 u6 6),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z734 15),Z4576,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1497,Z5598,Z1497,Z1497⟩,⟨(R u113 Z2574 113),Z6452,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3320,Z7216,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7575,(R u1 Z104 1)⟩,⟨(R Z996 u24 24),Z4844,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1826,Z5825,Z1826,Z1826⟩,⟨(R u88 Z2892 88),(R Z6718 u6 6),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4124 u84 84),(R Z7775 u37 37),(R u88 Z393 88)⟩,⟨Z1280,Z5153,Z1280,Z1280⟩,⟨(R u106 Z2113 106),(R Z6052 u6 6),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3087,(R Z6898 u6 6),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4408,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1375,(R Z5311 u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6211,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7045 u37 37),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4688,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1530,Z5649,Z1530,Z1530⟩,⟨Z2645,Z6500,Z2645,Z2645⟩,⟨Z3427,(R Z7240 u37 37),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3854,(R Z7629 u46 46),(R Z165 u12 12)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4878,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5860,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2953 113),Z6752,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4174,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1298,Z5190,Z1298,Z1298⟩,⟨Z2192,(R (R Z6088 u6 6) u46 46),Z2192,Z2192⟩,⟨(R Z3121 u108 108),(R Z6920 u6 6),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4462,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1405,Z5510,Z1405,Z1405⟩,⟨(R u49 Z2510 49),Z6248,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z7104,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4724,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5686,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2687,Z6591,Z2687,Z2687⟩,⟨Z3512,(R (R Z7285 u54 54) u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7338 u108 108),(R u65 Z23 65)⟩,⟨(R Z914 u84 84),(R Z4774 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5738,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,Z6663,Z2781,Z2781⟩⟩,⟨⟨(R u86 Z276 86),Z3885,(R Z7681 u108 108),(R u86 Z276 86)⟩,⟨(R u88 Z1156 88),(R Z5070 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,Z5968,Z2029,Z2029⟩,⟨(R u106 Z3003 106),Z6817,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z4246 u84 84),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1321,(R Z5252 u84 84),Z1321,Z1321⟩,⟨Z2295,Z6134,Z2295,Z2295⟩,⟨Z3177,(R (R Z6978 u6 6) u46 46),Z3177,Z3177⟩⟩,⟨⟨Z717,Z4538,Z717,Z717⟩,⟨Z1471,Z5562,Z1471,Z1471⟩,⟨(R u113 Z2540 113),(R Z6420 u37 37),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),Z7175,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3699,Z7396,(R u34 (R u1 Z45 1) 34)⟩,⟨Z972,Z4822,Z972,Z972⟩,⟨Z1810,Z5779,Z1810,Z1810⟩,⟨(R u127 Z2846 127),(R Z6688 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4028,(R Z7719 u46 46),(R u79 Z340 79)⟩,⟨Z1235,Z5130,Z1235,Z1235⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6023 u54 54),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 Z3050 127),(R (R Z6876 u54 54) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4360,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1338,(R Z5289 u84 84),Z1338,Z1338⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨Z3219,(R (R Z7025 u6 6) u54 54),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z743 79),Z4588,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1503,Z5613,Z1503,Z1503⟩,⟨(R u49 Z2597 49),(R Z6474 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R Z7223 u46 46),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R Z7584 u46 46),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),Z4855,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u34 Z1832 34),Z5831,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R Z2906 u104 104),(R (R Z6727 u6 6) u46 46),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4136,(R Z7796 u54 54),(R u1 Z408 1)⟩,⟨Z1286,Z5166,Z1286,Z1286⟩,⟨Z2135,(R Z6060 u6 6),Z2135,Z2135⟩,⟨Z3094,(R Z6904 u6 6),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z619 15),Z4422,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1388,Z5443,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6218 u46 46),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z7052,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u86 Z1535 86),Z5655,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2664,(R Z6514 u108 108),Z2664,Z2664⟩,⟨Z3456,Z7245,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3861,(R Z7635 u37 37),(R u76 Z176 76)⟩,⟨(R u88 (R u86 Z1113 86) 88),Z4882,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z1917,Z5866,Z1917,Z1917⟩,⟨Z2961,Z6761,Z2961,Z2961⟩⟩,⟨⟨Z465,Z4182,Z465,Z465⟩,⟨Z1302,(R Z5223 u84 84),Z1302,Z1302⟩,⟨Z2229,(R (R Z6094 u6 6) u54 54),Z2229,Z2229⟩,⟨(R u63 Z3125 63),(R (R Z6928 u6 6) u46 46),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z692 u6 6),Z4470,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1421,Z5522,Z1421,Z1421⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6272,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3259 127),(R Z7116 u54 54),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4732,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5702,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2696 u84 84),Z6600,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3525,(R Z7290 u54 54),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7342,(R u65 Z27 65)⟩,⟨Z924,(R Z4782 u84 84),Z924,Z924⟩,⟨(R Z1786 u33 33),Z5747,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u86 Z2794 86),(R Z6668 u54 54),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z290 86),Z3992,(R Z7685 u54 54),(R u86 Z290 86)⟩,⟨(R u88 Z1162 88),Z5103,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5982,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u106 Z3007 106),(R Z6827 u54 54),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4316,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1325,(R Z5264 u84 84),Z1325,Z1325⟩,⟨Z2326,Z6148,Z2326,Z2326⟩,⟨(R (R Z3201 u46 46) u54 54),(R Z6983 u6 6),(R (R Z3201 u46 46) u54 54),(R (R Z3201 u46 46) u54 54)⟩⟩,⟨⟨Z721,Z4550,Z721,Z721⟩,⟨Z1483,Z5578,Z1483,Z1483⟩,⟨(R u49 Z2545 49),(R Z6432 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3296 127),(R Z7184 u46 46),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,Z7441,(R u65 Z66 65)⟩,⟨Z979,Z4828,Z979,Z979⟩,⟨Z1815,Z5783,Z1815,Z1815⟩,⟨(R u127 Z2852 127),(R Z6703 u54 54),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4036,(R Z7726 u108 108),(R u79 Z346 79)⟩,⟨Z1259,Z5137,Z1259,Z1259⟩,⟨(R u40 Z2050 40),(R Z6031 u6 6),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3061 127),Z6882,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4370,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1343,(R Z5302 u84 84),Z1343,Z1343⟩,⟨(R u106 Z2381 106),Z6190,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3223,(R (R (R Z7029 u6 6) u54 54) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z747 79),Z4638,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1510,Z5629,Z1510,Z1510⟩,⟨(R u113 Z2622 113),Z6482,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z7227,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R Z7597 u37 37),(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),Z4860,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 Z1836 40),Z5835,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2920 49),Z6732,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4144,(R (R (R Z7810 u37 37) u54 54) u108 108),(R u1 Z426 1)⟩,⟨Z1290,Z5171,Z1290,Z1290⟩,⟨(R u106 Z2181 106),(R Z6078 u6 6),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3106,(R (R Z6909 u6 6) u37 37),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z634 15),Z4432,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1393,Z5465,Z1393,Z1393⟩,⟨Z2454,Z6223,Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R Z7066 u54 54),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4708,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u86 Z1540 86),Z5661,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2668,Z6530,Z2668,Z2668⟩,⟨Z3465,Z7259,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3868,Z7640,(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4894,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z1922 u102 102),Z5886,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2983,Z6766,Z2983,Z2983⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4194 u84 84),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1306,(R Z5229 u84 84),Z1306,Z1306⟩,⟨(R Z2237 u108 108),(R Z6099 u6 6),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3136 63),(R Z6934 u6 6),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z696 u6 6) u46 46),Z4492,(R (R Z696 u6 6) u46 46),(R (R Z696 u6 6) u46 46)⟩,⟨Z1427,Z5532,Z1427,Z1427⟩,⟨(R u113 Z2528 113),(R Z6286 u54 54),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R Z7126 u54 54),Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4756,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1627 u24 24),Z5709,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,(R (R Z6615 u37 37) u46 46),Z2700,Z2700⟩,⟨Z3560,Z7296,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,Z7321,(R u1 Z8 1)⟩,⟨(R Z885 u22 22),Z4764,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u88 Z1643 88),Z5715,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2732 113),(R (R Z6623 u37 37) u54 54),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R Z7661 u37 37),(R u65 Z227 65)⟩,⟨(R u86 Z1127 86),Z4901,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2016,(R Z5947 u54 54),Z2016,Z2016⟩,⟨Z2992,Z6776,Z2992,Z2992⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4214 u84 84),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1311,(R Z5237 u84 84),Z1311,Z1311⟩,⟨Z2248,Z6108,Z2248,Z2248⟩,⟨(R u127 Z3154 127),(R Z6968 u6 6),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z707,Z4508,Z707,Z707⟩,⟨(R u76 Z1439 76),Z5540,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2533 113),(R Z6330 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R Z7149 u37 37),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z7351 u54 54),(R u65 Z34 65)⟩,⟨Z961,Z4809,Z961,Z961⟩,⟨Z1797,Z5763,Z1797,Z1797⟩,⟨(R u63 Z2814 63),(R Z6678 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4006,(R Z7701 u46 46),(R u15 Z315 15)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5112,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u40 Z2039 40),(R Z5999 u37 37),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3013,(R Z6837 u54 54),Z3013,Z3013⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4338,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1330,(R Z5271 u84 84),Z1330,Z1330⟩,⟨Z2331,Z6158,Z2331,Z2331⟩,⟨Z3210,(R (R Z6990 u6 6) u54 54),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z730 15),Z4570,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1494,Z5584,Z1494,Z1494⟩,⟨(R u113 Z2569 113),Z6446,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3316,Z7191,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7569,(R u1 Z91 1)⟩,⟨Z990,Z4838,Z990,Z990⟩,⟨(R u34 Z1821 34),Z5788,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6713 u6 6),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z385 88),Z4046,Z7731,(R u88 Z385 88)⟩,⟨Z1267,Z5146,Z1267,Z1267⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6038 u6 6),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨Z3079,(R Z6890 u6 6),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z612 76),Z4400,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1369,(R Z5308 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2393 106),(R Z6203 u37 37),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3228,Z7040,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z752 79),Z4678,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1527,Z5643,Z1527,Z1527⟩,⟨(R u113 Z2634 113),Z6490,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z7236 u54 54),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3847,(R Z7624 u108 108),(R Z162 u12 12)⟩,⟨Z1075,Z4866,Z1075,Z1075⟩,⟨(R (R Z1867 u98 98) u104 104),Z5857,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2946 113),Z6748,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4166,(R (R Z7846 u54 54) u108 108),(R u65 Z446 65)⟩,⟨Z1295,Z5183,Z1295,Z1295⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z6084 u6 6) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R Z3118 u108 108),(R (R Z6915 u6 6) u54 54),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4454,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1399,Z5499,Z1399,Z1399⟩,⟨(R Z2504 u104 104),Z6230,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3252 127),Z7098,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4718,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u86 Z1546 86),Z5671,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2681,(R Z6584 u108 108),Z2681,Z2681⟩,⟨Z3496,(R Z7269 u37 37),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7331,(R u65 Z20 65)⟩,⟨(R Z889 u22 22),(R Z4771 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u88 Z1650 88),Z5729,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2744 113),(R Z6654 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,Z7675,(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),(R Z5061 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2025 u104 104),Z5962,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2998,Z6790,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z497 76),(R Z4238 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1317,(R Z5246 u84 84),Z1317,Z1317⟩,⟨(R (R Z2264 u12 12) u42 42),Z6124,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z6974 u6 6) u37 37),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,Z4516,Z713,Z713⟩,⟨Z1464,Z5547,Z1464,Z1464⟩,⟨(R u113 Z2537 113),Z6408,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),Z7171,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3647,(R Z7391 u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z966 u84 84),Z4818,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1801,Z5774,Z1801,Z1801⟩,⟨(R u127 Z2837 127),(R (R Z6683 u54 54) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4018,(R (R Z7707 u37 37) u108 108),(R u79 Z331 79)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5125,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z6012 u108 108),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u63 Z3037 63),(R (R Z6858 u37 37) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4354,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1335,(R Z5275 u84 84),Z1335,Z1335⟩,⟨Z2343,Z6166,Z2343,Z2343⟩,⟨Z3215,(R (R (R Z7011 u6 6) u37 37) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z737 15),Z4578,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1499,Z5602,Z1499,Z1499⟩,⟨(R u113 Z2576 113),Z6460,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3323,Z7218,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R Z7576 u54 54),(R u65 Z115 65)⟩,⟨Z1023,Z4848,Z1023,Z1023⟩,⟨(R u40 (R u34 Z1829 34) 40),Z5826,(R u40 (R u34 Z1829 34) 40),(R u40 (R u34 Z1829 34) 40)⟩,⟨(R u88 Z2898 88),(R Z6719 u6 6),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z396 88),Z4130,(R (R Z7787 u46 46) u108 108),(R u88 Z396 88)⟩,⟨Z1282,Z5154,Z1282,Z1282⟩,⟨(R u106 Z2115 106),(R Z6054 u6 6),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3088,(R (R Z6899 u6 6) u54 54),Z3088,Z3088⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4410,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1376,(R Z5312 u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6212,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7048 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z758,Z4690,Z758,Z758⟩,⟨(R u86 Z1531 86),Z5650,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2647,(R Z6503 u37 37),Z2647,Z2647⟩,⟨Z3451,Z7242,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3858,Z7631,(R Z167 u12 12)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4879,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1911,Z5863,Z1911,Z1911⟩,⟨(R u113 Z2955 113),Z6753,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4176,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1299,Z5191,Z1299,Z1299⟩,⟨Z2193,(R Z6090 u6 6),Z2193,Z2193⟩,⟨(R Z3122 u108 108),(R Z6921 u6 6),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4464,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1407,Z5511,Z1407,Z1407⟩,⟨(R u49 Z2511 49),Z6252,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R Z7105 u54 54),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z811,Z4726,Z811,Z811⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5693,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2690,Z6592,Z2690,Z2690⟩,⟨Z3517,(R Z7286 u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7339 u46 46),(R u65 Z24 65)⟩,⟨Z917,(R Z4776 u84 84),Z917,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5739,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2783 86),Z6664,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u86 Z281 86),Z3978,(R Z7682 u46 46),(R u86 Z281 86)⟩,⟨(R u88 Z1158 88),(R Z5071 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5970,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨Z3004,Z6818,Z3004,Z3004⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R Z4248 u84 84),(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1322,(R Z5254 u84 84),Z1322,Z1322⟩,⟨(R (R Z2317 u37 37) u46 46),Z6136,(R (R Z2317 u37 37) u46 46),(R (R Z2317 u37 37) u46 46)⟩,⟨(R (R Z3198 u46 46) u54 54),(R Z6979 u6 6),(R (R Z3198 u46 46) u54 54),(R (R Z3198 u46 46) u54 54)⟩⟩,⟨⟨Z718,Z4540,Z718,Z718⟩,⟨Z1479,Z5563,Z1479,Z1479⟩,⟨Z2541,Z6426,Z2541,Z2541⟩,⟨(R u127 Z3293 127),Z7176,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,(R Z7397 u54 54),(R u65 Z62 65)⟩,⟨Z973,Z4823,Z973,Z973⟩,⟨Z1812,Z5780,Z1812,Z1812⟩,⟨(R u127 Z2847 127),(R Z6691 u46 46),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4030,(R Z7721 u54 54),(R u79 Z341 79)⟩,⟨Z1236,Z5134,Z1236,Z1236⟩,⟨(R u40 Z2047 40),Z6026,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3051 127),(R Z6877 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4362,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1339,(R Z5291 u84 84),Z1339,Z1339⟩,⟨(R u106 Z2375 106),Z6184,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3220,(R Z7026 u6 6),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z744 79),Z4628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1504,Z5614,Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R Z6475 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,Z7224,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z7585,(R u65 Z126 65)⟩,⟨Z1049,Z4856,Z1049,Z1049⟩,⟨(R u34 Z1833 34),Z5832,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2912,(R Z6728 u6 6),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z4138,(R (R Z7806 u37 37) u54 54),(R u1 Z414 1)⟩,⟨Z1287,Z5167,Z1287,Z1287⟩,⟨(R u106 Z2168 106),(R Z6066 u6 6),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3096,(R Z6905 u6 6),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z620 15),Z4424,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1389,Z5454,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6219 u46 46),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3240 63),Z7053,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4700,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u86 Z1537 86),Z5658,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2665,(R Z6516 u108 108),Z2665,Z2665⟩,⟨Z3458,(R Z7246 u54 54),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3862,Z7637,(R u76 Z178 76)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4889,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z1918 u102 102),Z5869,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,(R Z6762 u54 54),Z2965,Z2965⟩⟩,⟨⟨Z476,Z4184,Z476,Z476⟩,⟨Z1303,(R Z5224 u84 84),Z1303,Z1303⟩,⟨Z2230,(R (R Z6095 u6 6) u54 54),Z2230,Z2230⟩,⟨(R u63 Z3126 63),(R Z6929 u6 6),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z693 u6 6) u46 46),Z4474,(R (R Z693 u6 6) u46 46),(R (R Z693 u6 6) u46 46)⟩,⟨(R u76 Z1423 76),Z5526,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2525 113),(R Z6276 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),Z7117,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4751 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5704,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2697 u84 84),(R Z6608 u37 37),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3536,Z7291,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7345 u37 37),(R u65 Z28 65)⟩,⟨Z926,(R Z4783 u84 84),Z926,Z926⟩,⟨(R Z1787 u33 33),Z5748,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u86 Z2797 86),Z6670,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z295 u102 102),Z3994,Z7686,(R Z295 u102 102)⟩,⟨(R u88 Z1165 88),Z5104,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2035 40),Z5986,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u106 Z3008 106),Z6828,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨Z1326,(R Z5265 u84 84),Z1326,Z1326⟩,⟨Z2327,(R Z6150 u108 108),Z2327,Z2327⟩,⟨(R (R Z3202 u46 46) u54 54),(R (R Z6984 u6 6) u37 37),(R (R Z3202 u46 46) u54 54),(R (R Z3202 u46 46) u54 54)⟩⟩,⟨⟨Z722,Z4558,Z722,Z722⟩,⟨Z1490,Z5579,Z1490,Z1490⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6434 u46 46),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3297 127),Z7185,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R Z7442 u54 54),(R u65 Z67 65)⟩,⟨Z980,Z4830,Z980,Z980⟩,⟨Z1817,Z5784,Z1817,Z1817⟩,⟨Z2855,Z6706,Z2855,Z2855⟩⟩,⟨⟨Z349,Z4038,(R Z7727 u46 46),Z349⟩,⟨Z1260,Z5138,Z1260,Z1260⟩,⟨Z2083,(R Z6032 u6 6),Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z6883 u54 54),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4374,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1355,(R Z5303 u84 84),Z1355,Z1355⟩,⟨Z2384,Z6192,Z2384,Z2384⟩,⟨Z3224,(R (R (R Z7032 u6 6) u46 46) u54 54),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z748 79),Z4640,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1512,Z5638,Z1512,Z1512⟩,⟨(R u113 Z2623 113),Z6483,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,(R Z7230 u37 37),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7604,(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),Z4862,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z1837 40),Z5836,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2921 49),Z6735,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4146,(R (R Z7811 u37 37) u108 108),(R u65 Z434 65)⟩,⟨Z1291,Z5178,Z1291,Z1291⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6079 u6 6),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3108,(R Z6911 u6 6),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z645 79),Z4438,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1394,Z5469,Z1394,Z1394⟩,⟨(R Z2477 u46 46),(R Z6225 u54 54),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3248 127),Z7079,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4710,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u86 Z1541 86),Z5662,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2670,Z6532,Z2670,Z2670⟩,⟨Z3488,(R Z7260 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3873,(R Z7641 u54 54),Z194⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4895,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1923,Z5887,Z1923,Z1923⟩,⟨(R Z2986 u42 42),Z6767,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4198 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1307,(R Z5231 u84 84),Z1307,Z1307⟩,⟨(R Z2238 u108 108),(R Z6100 u6 6),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R Z6935 u6 6),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z4498,(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨(R u76 Z1430 76),Z5534,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2529 113),(R Z6287 u54 54),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z7127,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4757,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1628 u24 24),Z5711,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2713 49),(R (R Z6616 u37 37) u46 46),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3566,(R Z7299 u37 37),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7327 u108 108),(R u1 Z12 1)⟩,⟨(R Z886 u22 22),Z4765,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1645,Z5716,Z1645,Z1645⟩,⟨(R u113 Z2738 113),(R (R Z6624 u37 37) u54 54),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R (R Z7662 u37 37) u108 108),(R u65 Z232 65)⟩,⟨Z1129,Z4902,Z1129,Z1129⟩,⟨Z2019,(R Z5954 u6 6),Z2019,Z2019⟩,⟨(R u106 Z2994 106),(R Z6777 u54 54),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4216 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1314,(R Z5241 u84 84),Z1314,Z1314⟩,⟨Z2250,Z6110,Z2250,Z2250⟩,⟨(R u127 Z3162 127),(R (R Z6969 u6 6) u54 54),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,Z4510,Z708,Z708⟩,⟨(R Z1442 u84 84),Z5541,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2534 113),Z6338,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R (R Z7165 u54 54) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7352,Z35⟩,⟨Z962,Z4810,Z962,Z962⟩,⟨Z1798,Z5764,Z1798,Z1798⟩,⟨(R u63 Z2815 63),(R Z6679 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4008,Z7702,(R u15 Z318 15)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5113,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z2040 40),Z6006,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3018,Z6838,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4340,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1332,(R Z5272 u84 84),Z1332,Z1332⟩,⟨Z2338,(R Z6162 u54 54),Z2338,Z2338⟩,⟨Z3211,(R Z6991 u6 6),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),Z4572,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1495,Z5585,Z1495,Z1495⟩,⟨(R u113 Z2571 113),Z6448,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3317,Z7199,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,Z7572,(R u1 Z92 1)⟩,⟨(R Z991 u24 24),Z4839,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u34 Z1822 34),Z5823,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2886,(R Z6714 u6 6),Z2886,Z2886⟩⟩,⟨⟨Z390,Z4048,(R Z7732 u54 54),Z390⟩,⟨Z1268,Z5147,Z1268,Z1268⟩,⟨(R u106 Z2110 106),(R Z6040 u6 6),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3085,(R Z6892 u6 6),Z3085,Z3085⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4404,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1370,(R Z5309 u84 84),Z1370,Z1370⟩,⟨(R Z2398 u102 102),(R Z6204 u37 37),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3229,Z7041,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z753 79),Z4680,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u86 Z1528 86),Z5647,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2635 113),Z6492,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,Z7237,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3848,(R (R Z7625 u54 54) u108 108),(R Z163 u12 12)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4867,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5858,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u113 Z2947 113),Z6749,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4168,(R (R Z7848 u54 54) u108 108),(R u65 Z447 65)⟩,⟨Z1296,Z5187,Z1296,Z1296⟩,⟨Z2189,(R (R Z6086 u6 6) u46 46),Z2189,Z2189⟩,⟨Z3119,(R Z6916 u6 6),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z657 79),Z4456,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1401,Z5503,Z1401,Z1401⟩,⟨(R (R Z2505 u104 104) u108 108),Z6232,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3253 127),Z7101,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4720,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1549,Z5683,Z1549,Z1549⟩,⟨Z2684,(R Z6588 u46 46),Z2684,Z2684⟩,⟨Z3498,(R (R Z7270 u37 37) u54 54),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7332,(R u65 Z21 65)⟩,⟨(R u86 Z907 86),(R Z4772 u84 84),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1655,Z5730,Z1655,Z1655⟩,⟨(R u113 Z2745 113),(R Z6656 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R Z7679 u108 108),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z5062 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),Z5963,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3001 106),Z6815,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z4240 u84 84),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1318,(R Z5247 u84 84),Z1318,Z1318⟩,⟨(R (R Z2266 u12 12) u42 42),Z6126,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3166 127),(R Z6976 u6 6),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,Z4524,Z715,Z715⟩,⟨Z1465,Z5548,Z1465,Z1465⟩,⟨(R u113 Z2538 113),Z6414,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R Z7172 u54 54),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R Z7392 u46 46),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4820,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1808,Z5775,Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R (R Z6684 u54 54) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4020,(R (R Z7708 u37 37) u46 46),(R u79 Z334 79)⟩,⟨(R u88 Z1228 88),Z5127,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6018,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u127 Z3045 127),(R (R Z6861 u37 37) u54 54),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4356,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1336,(R Z5276 u84 84),Z1336,Z1336⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨Z3216,(R (R (R Z7012 u6 6) u37 37) u46 46),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z741 15),Z4580,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1500,Z5604,Z1500,Z1500⟩,⟨(R Z2593 u98 98),Z6470,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3324,Z7221,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,Z7577,(R u65 Z116 65)⟩,⟨Z1037,Z4849,Z1037,Z1037⟩,⟨(R u40 (R u34 Z1830 34) 40),Z5828,(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,⟨(R u88 Z2900 88),(R Z6720 u6 6),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z401 u104 104),Z4132,(R Z7788 u108 108),(R Z401 u104 104)⟩,⟨Z1283,Z5155,Z1283,Z1283⟩,⟨(R u106 Z2116 106),(R Z6056 u6 6),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3091,(R Z6900 u6 6),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4418,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1381,Z5419,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6214 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z7050,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1532,Z5652,Z1532,Z1532⟩,⟨Z2654,Z6511,Z2654,Z2654⟩,⟨Z3452,(R Z7243 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3859,(R Z7632 u54 54),(R u76 Z172 76)⟩,⟨(R u86 Z1109 86),Z4880,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z1912,Z5864,Z1912,Z1912⟩,⟨(R u113 Z2956 113),(R Z6759 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z4178,Z455,Z455⟩,⟨Z1300,Z5192,Z1300,Z1300⟩,⟨Z2198,(R Z6091 u6 6),Z2198,Z2198⟩,⟨(R Z3123 u108 108),(R (R Z6924 u6 6) u37 37),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z669,Z4466,Z669,Z669⟩,⟨Z1409,Z5520,Z1409,Z1409⟩,⟨(R u49 Z2515 49),Z6260,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z7106,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4728,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5694,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2694,(R Z6595 u54 54),Z2694,Z2694⟩,⟨Z3521,(R Z7287 u46 46),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7340,(R u65 Z25 65)⟩,⟨Z922,(R Z4780 u84 84),Z922,Z922⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5741,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R u86 Z2788 86),(R Z6666 u54 54),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z285 86),(R Z3982 u84 84),(R (R Z7683 u46 46) u54 54),(R u86 Z285 86)⟩,⟨(R u88 Z1159 88),(R Z5072 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5978,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u106 Z3005 106),(R Z6824 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4250 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1323,(R Z5257 u84 84),Z1323,Z1323⟩,⟨(R Z2318 u46 46),(R Z6138 u37 37),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3199 u54 54),(R (R Z6980 u6 6) u54 54),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z719,Z4542,Z719,Z719⟩,⟨Z1480,Z5573,Z1480,Z1480⟩,⟨(R u49 Z2543 49),Z6428,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),Z7177,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7420,(R u65 Z63 65)⟩,⟨Z974,Z4824,Z974,Z974⟩,⟨Z1813,Z5781,Z1813,Z1813⟩,⟨(R u127 Z2849 127),(R (R Z6695 u46 46) u54 54),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4032,(R (R Z7723 u46 46) u108 108),(R u79 Z343 79)⟩,⟨Z1247,Z5135,Z1247,Z1247⟩,⟨(R u40 Z2048 40),Z6028,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3056 127),(R Z6878 u46 46),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4364,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1340,(R Z5299 u84 84),Z1340,Z1340⟩,⟨Z2377,Z6186,Z2377,Z2377⟩,⟨Z3221,(R (R (R Z7027 u6 6) u46 46) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z745 79),Z4634,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1506,Z5615,Z1506,Z1506⟩,⟨(R u49 Z2610 49),(R Z6476 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R Z7225 u54 54),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,(R Z7586 u54 54),(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),Z4857,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u34 Z1834 34),Z5833,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2914 49),(R (R Z6729 u6 6) u54 54),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R Z7807 u37 37),(R u1 Z415 1)⟩,⟨Z1288,Z5168,Z1288,Z1288⟩,⟨(R u106 Z2169 106),(R Z6068 u6 6),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3099,(R Z6906 u6 6),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z4426,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1390,Z5460,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6220 u46 46),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),Z7055,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4704,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1538,Z5659,Z1538,Z1538⟩,⟨Z2666,(R Z6519 u46 46),Z2666,Z2666⟩,⟨Z3460,Z7247,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3864,(R Z7638 u108 108),(R u76 Z182 76)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4890,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z1919 u102 102),Z5870,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2976,Z6763,Z2976,Z2976⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4186,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1304,(R Z5225 u84 84),Z1304,Z1304⟩,⟨Z2235,(R (R Z6096 u6 6) u54 54),Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R (R Z6930 u6 6) u54 54),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4476,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1424,Z5528,Z1424,Z1424⟩,⟨(R u113 Z2526 113),(R Z6280 u46 46),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z7123 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4754,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5706,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2698 u84 84),(R (R Z6610 u37 37) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3542,(R Z7292 u54 54),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7348 u108 108),(R u65 Z29 65)⟩,⟨Z940,Z4802,Z940,Z940⟩,⟨(R Z1788 u33 33),Z5749,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2800 u102 102),Z6672,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z300,Z3996,(R Z7687 u54 54),Z300⟩,⟨Z1167,Z5105,Z1167,Z1167⟩,⟨(R u40 Z2036 40),Z5988,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3009,(R Z6834 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z524 15),Z4322,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1327,(R Z5266 u84 84),Z1327,Z1327⟩,⟨Z2328,(R Z6152 u108 108),Z2328,Z2328⟩,⟨(R (R Z3203 u46 46) u54 54),(R Z6986 u6 6),(R (R Z3203 u46 46) u54 54),(R (R Z3203 u46 46) u54 54)⟩⟩,⟨⟨Z723,Z4560,Z723,Z723⟩,⟨Z1491,Z5581,Z1491,Z1491⟩,⟨(R u49 Z2550 49),(R Z6435 u46 46),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),(R Z7186 u54 54),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z7486 u54 54),(R u65 Z69 65)⟩,⟨Z984,Z4834,Z984,Z984⟩,⟨Z1818,Z5785,Z1818,Z1818⟩,⟨Z2859,(R Z6710 u54 54),Z2859,Z2859⟩⟩,⟨⟨Z353,Z4040,(R (R Z7728 u46 46) u54 54),Z353⟩,⟨Z1262,Z5140,Z1262,Z1262⟩,⟨Z2096,(R Z6034 u6 6),Z2096,Z2096⟩,⟨(R u127 Z3063 127),(R Z6884 u6 6),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4376,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1356,(R Z5304 u84 84),Z1356,Z1356⟩,⟨(R u106 Z2386 106),Z6198,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3225,(R (R Z7034 u6 6) u54 54),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z749 79),Z4644,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1513,Z5639,Z1513,Z1513⟩,⟨(R u113 Z2624 113),(R Z6486 u54 54),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,(R Z7233 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3829,(R Z7609 u37 37),Z139⟩,⟨(R u86 Z1058 86),Z4863,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1854,Z5853,Z1854,Z1854⟩,⟨(R u49 Z2932 49),Z6745,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4150,(R (R Z7815 u37 37) u54 54),(R u65 Z437 65)⟩,⟨Z1292,Z5179,Z1292,Z1292⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6080 u6 6),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3110,(R (R Z6912 u6 6) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),Z4448,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1395,Z5471,Z1395,Z1395⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6226 u54 54),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3249 127),(R Z7080 u54 54),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4712,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1542,Z5668,Z1542,Z1542⟩,⟨Z2671,(R Z6572 u37 37),Z2671,Z2671⟩,⟨Z3489,Z7262,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,Z7642,(R u65 Z221 65)⟩,⟨(R u86 Z1120 86),Z4898,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1977,Z5902,Z1977,Z1977⟩,⟨(R Z2989 u42 42),Z6768,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4202 u84 84),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1308,(R Z5232 u84 84),Z1308,Z1308⟩,⟨(R Z2240 u108 108),Z6102,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z6944 u6 6) u54 54),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,Z4500,Z702,Z702⟩,⟨(R u76 Z1432 76),Z5536,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2530 113),(R Z6288 u54 54),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R Z7137 u37 37),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z864,Z4758,Z864,Z864⟩,⟨Z1629,Z5712,Z1629,Z1629⟩,⟨(R u49 Z2718 49),(R Z6618 u37 37),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3572,Z7304,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37708 ok37708)
