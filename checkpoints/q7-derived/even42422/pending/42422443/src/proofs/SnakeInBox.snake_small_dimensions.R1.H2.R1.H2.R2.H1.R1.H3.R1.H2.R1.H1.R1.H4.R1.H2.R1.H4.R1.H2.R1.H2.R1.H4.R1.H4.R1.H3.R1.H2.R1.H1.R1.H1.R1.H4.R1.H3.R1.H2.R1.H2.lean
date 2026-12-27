import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s39213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 7748515297854340235284) (lf 57349)) (node (lf 131403384938639) (lf 1008923977362178134) (lf 936856480538820676) (lf 131403384938639)) (node (lf 133605092909203) (lf 9298140892434703007788) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722499121) (lf 1062972118746890278) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570453523) (lf 3375481) (lf 9003056034351061729318) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 113260167282716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 8265006138411358617658) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880279) (lf 1099000916571226162) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186381) (lf 117660831105064) (lf 891816085010481200) (lf 103914386186381)) (node (lf 103916399599773) (lf 1008908577555300392) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471084095537232) (lf 1117010363385823304) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304224719037) (lf 111063492919370) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31339370061863) (lf 954865386523361338) (lf 9002947954557074407474) (lf 31339370061863)) (node (lf 44535120453701) (lf 8264925065921484406828) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 1004384090159480844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293443) (lf 8707691942095406694412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3342667) (lf 990873288056700948) (lf 172037)) (node (lf 11216124826914795126824) (lf 783712100156768284) (lf 936857580050448454) (lf 11216124826914795126824)) (node (lf 46734814781461) (lf 8855301942174068244526) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 1044940128319766570) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295474325) (lf 3441023) (lf 7305739408983605051434) (lf 14295474325)) (node (lf 136352328261814) (lf 8265123215508996046876) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003407855819) (lf 963875879145504832) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955257345633878072) (lf 1044957721445335096) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 221207) (lf 864785697394393132) (lf 108857557303344) (lf 221207)) (node (lf 516151) (lf 117653516124200) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 136353267253326) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 1044957723190165586) (lf 1056879) (lf 1056879))) (node (node (lf 102815948431499) (lf 1080971125838446656) (lf 7305793459875714990136) (lf 102815948431499)) (node (lf 129207314800843) (lf 7822257251347178405932) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 122604942458892) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 8707754992490189996044) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11476885643) (lf 3359067) (lf 1044926379994775590) (lf 11476885643)) (node (lf 466995) (lf 7822194192156302082076) (lf 9003056057440805912656) (lf 466995)) (node (lf 117112149942421) (lf 8855392014166615818286) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 122609103093808) (lf 16846315699) (lf 16846315699))) (node (node (lf 12349259924) (lf 89620667236380) (lf 8707755008982864412714) (lf 12349259924)) (node (lf 102816351084699) (lf 1080958476085461032) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 9298086860234290741312) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 1099000917242314812) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362346525) (lf 1116999921515298860) (lf 1044950569250865200) (lf 4362346525)) (node (lf 140750441922744) (lf 1008919572671741992) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 138553095848026) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 1099005867393450088) (lf 2023615) (lf 2023615))) (node (node (lf 4094009387) (lf 138551552344136) (lf 1098979471933505592) (lf 4094009387)) (node (lf 114912858267791) (lf 954857684640268332) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845590572) (lf 1004406080929234964) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326251) (lf 828743699055116308) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1171471) (lf 3260777) (lf 7231970444888118886438) (lf 1171471)) (node (lf 1499191) (lf 864776895194464284) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1080963973643829302) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205973) (lf 1004406082942500914) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698373275) (lf 107214061027368) (lf 97862440861744) (lf 14698373275)) (node (lf 33539064438813) (lf 864791188308672552) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520860) (lf 15033172040) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 909835989198389318) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 30239724199943) (lf 12215148598) (lf 8560118010396182773810) (lf 30239724199943)) (node (lf 14228693186) (lf 1117012562409111592) (lf 14228693186) (lf 14228693186)) (node (lf 1892455) (lf 9150566961834990714964) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 9002776796880513089548) (lf 17249050873) (lf 17249050873))) (node (node (lf 103365704237196) (lf 954876383787122766) (lf 8560226102284798001212) (lf 103365704237196)) (node (lf 16175079633) (lf 8265069181109560524844) (lf 16175079633) (lf 16175079633)) (node (lf 7584210991) (lf 1062972117538930708) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 8560090972305744085012) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3227975) (lf 9002893894868871446548) (lf 155655)) (node (lf 1071961176664227982) (lf 1135024766928781398) (lf 8117513256112264724548) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 9150666019036560490540) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225344864161882050265136) (lf 860285396771553322) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161191059) (lf 3539321) (lf 891806189405732906) (lf 14161191059)) (node (lf 8120639543) (lf 123155772080156) (lf 8120639543) (lf 8120639543)) (node (lf 12691900403601495457864) (lf 1080966172667084858) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577650871) (lf 1004410481391730744) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 123158389325864) (lf 990895278289027120) (lf 121506572181645)) (node (lf 139101174472877) (lf 105557948629032) (lf 139101174472877) (lf 139101174472877)) (node (lf 106390194929471083827036192) (lf 1117012562409111624) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139104664527069) (lf 1062972121162809418) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7046832169) (lf 1080966176089964602) (lf 1062947375842787378) (lf 7046832169)) (node (lf 57729796874311) (lf 6863008545114027376684) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820872) (lf 860285394758287372) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195149) (lf 7453331359479384997900) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3490127) (lf 8560280123490093989908) (lf 2617434119)) (node (lf 3959873587) (lf 85766739132444) (lf 990900775847395398) (lf 3959873587)) (node (lf 51133264076821) (lf 954858784151896110) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153054011597586640) (lf 105015306240048) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3691175943) (lf 102265520676922) (lf 9002839863767970807850) (lf 3691175943)) (node (lf 32439015923739) (lf 8855446047466539712540) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 1116998268757803072) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 882810542942093372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778263) (lf 11544059948) (lf 1098987168514752560) (lf 778263)) (node (lf 1564855) (lf 136347495497768) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 123159530176596) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 122610311200856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 129204361715851) (lf 1597512) (lf 9002893914660080746552) (lf 129204361715851)) (node (lf 1053955576127045770) (lf 9297996777246626889772) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 1099000914021089292) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 9002956940865608237068) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155085) (lf 3375457) (lf 6936777503711955402790) (lf 1155085)) (node (lf 417813) (lf 9297933718055750565916) (lf 1098993765584666706) (lf 417813)) (node (lf 134705007206549) (lf 9298167915131978907694) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566579) (lf 14965997616) (lf 8389566579) (lf 8389566579))) (node (node (lf 3959660571) (lf 927848736091652124) (lf 8707800044979138199594) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 837765192095219752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 9150539929242110165056) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255135803) (lf 1004413780731969604) (lf 8255135803) (lf 8255135803))) (node (node (lf 1400995) (lf 107214061240366) (lf 129749620555824) (lf 1400995)) (node (lf 680003) (lf 963886874261880872) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 136355548954736) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 7748299120674179547148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4094042157) (lf 14228676692) (lf 7748515319844572790844) (lf 4094042157)) (node (lf 8781650092566125265038) (lf 1080958476085690412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 1004413777510744084) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178801) (lf 936830091722620948) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1695887) (lf 3244397) (lf 9002857875967457067046) (lf 1695887)) (node (lf 93696104730989123407757334) (lf 8855301932278463594524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 123157516910646) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863572) (lf 1004413779524010034) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 33537050976269) (lf 102265520603176) (lf 846777889042399280) (lf 33537050976269)) (node (lf 4362575901) (lf 954863182198259752) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 954876376337989704) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 108864469663814) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10847144912193109426215) (lf 963877534855512118) (lf 846774592386596914) (lf 10847144912193109426215)) (node (lf 47834058006599) (lf 1135030259721961512) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 8265123247394833252438) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 936825693676109836) (lf 17249018097) (lf 17249018097))) (node (node (lf 129754989961356) (lf 1117005970372755534) (lf 990895278289256508) (lf 129754989961356)) (node (lf 63228026216531) (lf 7896161321232462676012) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194319) (lf 860285396503117862) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 7748461254658811691028) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 7748542319452104507412) (lf 1335435)) (node (lf 62125695688749) (lf 1080987066810892384) (lf 1044942872669519940) (lf 62125695688749)) (node (lf 51133264076883) (lf 8264961095818015064110) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192107241) (lf 882810541734133802) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161240211) (lf 3391869) (lf 990885382684278826) (lf 14161240211)) (node (lf 4362543145) (lf 8265069172313467502620) (lf 4362543145) (lf 4362543145)) (node (lf 67626206978123) (lf 123157785346106) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 936853738202202168) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 990878240020267148) (lf 136352529055784) (lf 891820483057057840) (lf 990878240020267148)) (node (lf 1135012671898730668) (lf 963875879145439272) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 140752589668560) (lf 1117024657037197384) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445872513900345131228) (lf 1004423677142073424) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1400875) (lf 107215269199936) (lf 9003056040948131495986) (lf 1400875)) (node (lf 57730333745221) (lf 7822239236948668891180) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803303) (lf 860290892316508172) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 8560136003903971360780) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033271307) (lf 3162451) (lf 8707628905994274553894) (lf 5033271307)) (node (lf 133603213631667) (lf 1080949679992406044) (lf 9003056051943247773766) (lf 133603213631667)) (node (lf 64327672045637) (lf 1116988373153153070) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 105015977410608) (lf 7718199347) (lf 7718199347))) (node (node (lf 1499287) (lf 774708756574732316) (lf 7674692304856976687146) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 837764092583575592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 117660629778496) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 1004418178241675324) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1564827) (lf 954870334929666092) (lf 1098989367538040880) (lf 1564827)) (node (lf 96718788228421268288241712) (lf 14362001448) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990891) (lf 119861129461846) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 129757338239064) (lf 2105567) (lf 2105567))) (node (node (lf 8633859947400709554314) (lf 117658683621448) (lf 7748542339243313807416) (lf 8633859947400709554314)) (node (lf 44535523139655) (lf 7822284272944942678060) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 1004396185324437524) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 8707908114877520871436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1206988891270258698) (lf 3490145) (lf 9002812839971183280166) (lf 1206988891270258698)) (node (lf 466965) (lf 100066027552796) (lf 1062977062656868440) (lf 466965)) (node (lf 1098999269653364884) (lf 7822284278442500816950) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566565) (lf 127558314950704) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 1062942977796276266) (lf 10537361555)) (node (lf 1548349) (lf 927837185984806952) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 9150593972437638709312) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 122608700555332) (lf 16980598971) (lf 16980598971))) (node (node (lf 6778363945) (lf 963877534318641198) (lf 1062977062656868400) (lf 6778363945)) (node (lf 1728707) (lf 1135023662652096552) (lf 1728707) (lf 1728707)) (node (lf 827461) (lf 8043735292514105196622) (lf 827461) (lf 827461)) (node (lf 8658067553) (lf 6789167508031340363788) (lf 8658067553) (lf 8658067553))) (node (node (lf 4094009357) (lf 15033720928) (lf 8707746011679214305340) (lf 4094009357)) (node (lf 62127843434569) (lf 116559775957036) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039063399416036) (lf 1004418175557320724) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391797) (lf 1062930883168043028) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1171597) (lf 3441009) (lf 8560226090190170095654) (lf 1171597)) (node (lf 101717107859607) (lf 927827290380369948) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 8855392018564662329398) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 105015306551346) (lf 2023543) (lf 2023543))) (node (node (lf 85835946946058649289785356) (lf 13086818344) (lf 936849882931986480) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 1116992771199516712) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 981901273039798344) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 1044943978019749958) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100067236438178) (lf 1008913531129298998) (lf 7305793456577180106802) (lf 100067236438178)) (node (lf 98531217785703672605851654) (lf 6715398563727063498796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 9150666042126304673878) (lf 15638257831) (lf 15638257831)) (node (lf 17248952513) (lf 1062926485121531916) (lf 17248952513) (lf 17248952513))) (node (node (lf 25841409253391) (lf 1008922875703066708) (lf 9003002003250161090620) (lf 25841409253391)) (node (lf 102158438020455122562727954) (lf 9150539918246993887276) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 1004406082137194534) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 7231970434992514236436) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 106663500726410) (lf 3195211) (lf 945837291514511380) (lf 106663500726410)) (node (lf 35737416605737) (lf 1135030264486920288) (lf 9003056050843736145988) (lf 35737416605737)) (node (lf 51132995625029) (lf 7600923345159537033262) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507057856721) (lf 1004418177033715754) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704491029) (lf 3539325) (lf 6936777505910978658346) (lf 5704491029)) (node (lf 12953526455) (lf 9150539909450900865052) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139091) (lf 9298167921729048674362) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 105015709204536) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270363) (lf 878297596391964716) (lf 1044942872669356080) (lf 270363)) (node (lf 1135012671898615964) (lf 1135012667535654952) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 942183) (lf 117661569302606) (lf 942183) (lf 942183)) (node (lf 9335178535360133824700) (lf 115461539430482) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10994736881380184383498) (lf 954868685058244672) (lf 8117414170323392626744) (lf 10994736881380184383498)) (node (lf 58829979639883) (lf 9297978762848117375020) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033582820) (lf 1004411577950584844) (lf 131957033582820) (lf 131957033582820)) (node (lf 3326229) (lf 882782498684698636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476770955) (lf 3408215) (lf 882796790993518630) (lf 11476770955)) (node (lf 1089973376620322978) (lf 6715389547731715719196) (lf 990906273405534288) (lf 1089973376620322978)) (node (lf 121510330785989) (lf 136351119769646) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662515) (lf 122608700391472) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 7674728333653995716650) (lf 14429905047)) (node (lf 138001394393267) (lf 927836086473162792) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605909) (lf 136352327729216) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315186360) (lf 1044940129527726140) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1826967) (lf 1008900885470511148) (lf 1062963868517138480) (lf 1826967)) (node (lf 141300197728441) (lf 16643981352) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 138552827412566) (lf 1990819) (lf 1990819)) (node (lf 2056415) (lf 1062972122370768988) (lf 2056415) (lf 2056415))) (node (node (lf 3288703019) (lf 131952334995528) (lf 9002956965054864048184) (lf 3288703019)) (node (lf 100949364644900102929432590) (lf 9150449846254446313516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 1004400583371014164) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424553) (lf 6936741465019331723284) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11610988683) (lf 3195235) (lf 7674674288259443916838) (lf 11610988683)) (node (lf 958525) (lf 102265050841116) (lf 958525) (lf 958525)) (node (lf 48934106587207) (lf 12214403126) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641320661) (lf 134155384815664) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550627475) (lf 1135014318951071772) (lf 846774590507466800) (lf 12550627475)) (node (lf 68723839311931) (lf 1080959575597105192) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 13825065032) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 1062957277017636932) (lf 16846250171) (lf 16846250171))) (node (node (lf 1315106069726691332) (lf 837769597188259894) (lf 7231952437086679138354) (lf 1315106069726691332)) (node (lf 11953940559313576148996) (lf 1117010363385823272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 8265105231896812109908) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 7674611223571009454092) (lf 8658034753) (lf 8658034753))) (node (node (lf 103915460059277) (lf 16644333688) (lf 8560181066288524214332) (lf 103915460059277)) (node (lf 1513271052884099144) (lf 131952938975276) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1135037413930598572) (lf 1004423673115541524) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424567) (lf 7305712375291212873748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13959807116) (lf 3539313) (lf 1098969576328855590) (lf 13959807116)) (node (lf 7010591510958326464662) (lf 1008892084880998428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 9150593966940080570422) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130803) (lf 1044957721042681906) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736230924) (lf 113262784528424) (lf 1044936275599491120) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 12482723880) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 1135023662652096584) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 1098987173548294214) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1035927981531652258) (lf 864793393975787578) (lf 7674737345251296985138) (lf 1035927981531652258)) (node (lf 117661570228418) (lf 95669054717996) (lf 117661570228418) (lf 117661570228418)) (node (lf 16577781927) (lf 122606687084582) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 6936804511016068513804) (lf 3187075) (lf 3187075))) (node (node (lf 91277957943849737030778894) (lf 1117009268907638868) (lf 891820484265033796) (lf 91277957943849737030778894)) (node (lf 120410819158163) (lf 9150548925446248644652) (lf 120410819158163) (lf 120410819158163)) (node (lf 1974385) (lf 1004418176765280294) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 8560136008302017871892) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 882786896731209748) (lf 90117)) (node (lf 855780147877691534) (lf 1080981571400237142) (lf 8560226106682844512324) (lf 855780147877691534)) (node (lf 133605361344659) (lf 8855446056262632734764) (lf 133605361344659) (lf 133605361344659)) (node (lf 62129454063665) (lf 1098983323579875366) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 3424633) (lf 828755793683021866) (lf 10134659219)) (node (lf 1515577) (lf 116558702215196) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 9150449853951027707962) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577880247) (lf 860290895269298232) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572230797) (lf 119857706909736) (lf 909830483788398640) (lf 121506572230797)) (node (lf 139100906021037) (lf 1080966172666970152) (lf 139100906021037) (lf 139100906021037)) (node (lf 106389051217826615441096736) (lf 1135024762163740744) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 141304224653533) (lf 122609103208522) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 57727649128487) (lf 963877535123947578) (lf 9002956961756329164850) (lf 57727649128487)) (node (lf 48933166964805) (lf 8855220876281263800364) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 1004393985764278284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 9002839847275296391180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 1044916484390453268) (lf 4630683653)) (node (lf 11216124835161333678120) (lf 819740897712603164) (lf 8560226107782356140102) (lf 11216124835161333678120)) (node (lf 64327135158293) (lf 9150449847353957941294) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085498367919587536) (lf 1044957720505810986) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 116558702747794) (lf 3473791) (lf 7748461266753439596586) (lf 116558702747794)) (node (lf 1531963) (lf 8855419025868775440412) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 981890277923422272) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 1062972119954849848) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 221199) (lf 878307491996762156) (lf 990900775847247920) (lf 221199)) (node (lf 516143) (lf 119852807815208) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 138552290541646) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 1062972121699680338) (lf 1007735) (lf 1007735))) (node (node (lf 129204227498123) (lf 1116998271643877440) (lf 7748515317645549535288) (lf 129204227498123)) (node (lf 120410416439435) (lf 8264979109117012951084) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 1004423672578670604) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 9002902897670079692812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624369291) (lf 3391835) (lf 1062940778772693030) (lf 13624369291)) (node (lf 3825623061) (lf 8043555121041219354652) (lf 990907372917162066) (lf 3825623061)) (node (lf 134704470319253) (lf 8265105211006091182126) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 114362027737136) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 107212853280796) (lf 9002902914162754109482) (lf 1269787)) (node (lf 138001260109979) (lf 1116987273641295912) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057693) (lf 7896161332227578953792) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 891820491177246788) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830173) (lf 1135001675037114412) (lf 1098993765584617520) (lf 6509830173)) (node (lf 565315) (lf 1080977167783411752) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 131956428636256) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 666609713886167052) (lf 1958111) (lf 1958111))) (node (node (lf 3020251149) (lf 13825761358) (lf 9003002001051137835064) (lf 3020251149)) (node (lf 8781650092566125297862) (lf 963864884029227052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 882810540257738772) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 846758097833033748) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5301985295) (lf 3309929) (lf 8117414160427787976742) (lf 5301985295)) (node (lf 31339772796967) (lf 105563585773596) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 1116992771199664182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461525) (lf 882810542271004722) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8043618171440365453450) (lf 100066497314856) (lf 990889780730806320) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 100060390408232) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703452) (lf 16107044936) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329366077) (lf 1004413780866187334) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 56628540203047) (lf 13087719478) (lf 9002839868166017318962) (lf 56628540203047)) (node (lf 15302435010) (lf 1135026961187029032) (lf 15302435010) (lf 15302435010)) (node (lf 7047274567) (lf 9150593983432754987092) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 828739301008605196) (lf 17249050865) (lf 17249050865))) (node (node (lf 129754989961386) (lf 963883583041880142) (lf 8707800054874742849596) (lf 129754989961386)) (node (lf 131956429430990) (lf 8855364991469339918380) (lf 131956429430990) (lf 131956429430990)) (node (lf 7449731119) (lf 1098983322371915796) (lf 7449731119) (lf 7449731119)) (node (lf 3440955) (lf 9002812830075578630164) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 7453376399873705295892) (lf 155659)) (node (lf 8781505959233624260750) (lf 1008926176385433690) (lf 8707809066472044118084) (lf 8781505959233624260750)) (node (lf 8929206032956583854226) (lf 9298239971626505338924) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991998988336) (lf 1004400584847409194) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013723795) (lf 3187075) (lf 909820588183650346) (lf 12013723795)) (node (lf 35737953558569) (lf 131951865233436) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 1135009369000837178) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 891817741928415288) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121508719730837) (lf 131952334995496) (lf 1044938474622779440) (lf 121508719730837)) (node (lf 139101174472861) (lf 12885426216) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709958095056) (lf 1080987063388209224) (lf 123709958095056) (lf 123709958095056)) (node (lf 139104664527037) (lf 1099000918181838922) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7046897705) (lf 1116999922454822970) (lf 1098976173398622258) (lf 7046897705)) (node (lf 57730333745223) (lf 7084369473998944649260) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487820840) (lf 1004400582834143244) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244301) (lf 7674692288364302270476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 9003001981259928535060) (lf 4765048839)) (node (lf 3959840787) (lf 10469310492) (lf 1044943972181147718) (lf 3959840787)) (node (lf 64327403610181) (lf 963865983540854830) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 122607492284464) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 1335363) (lf 7231970447087142141994) (lf 5838921751)) (node (lf 67623924949035) (lf 9150666010240467468316) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 1135012667535720512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 1004410481660166204) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86441664369572614215221262) (lf 13087637548) (lf 111056580591664) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 138546787188776) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 131955623329876) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 127556167467096) (lf 2105595) (lf 2105595))) (node (node (lf 129205167022219) (lf 113262784528456) (lf 7453376419664914595896) (lf 129205167022219)) (node (lf 1053962173196812426) (lf 864785691287486508) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846266603) (lf 860278798225293332) (lf 16846266603) (lf 16846266603)) (node (lf 3195173) (lf 990868890010189836) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9887652997285959254020) (lf 3408225) (lf 7674647266661679644710) (lf 9887652997285959254020)) (node (lf 958515) (lf 7084333436405832597532) (lf 9003002015344788996178) (lf 958515)) (node (lf 134704470204565) (lf 9150666020136072118318) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 120959097602096) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 954870333855924252) (lf 9002956957358282653738) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 864786790262095912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977949) (lf 9150548936441364922432) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599027) (lf 1004417079266902084) (lf 16980599027) (lf 16980599027))) (node (node (lf 1466531) (lf 11678277678) (lf 134148203937840) (lf 1466531)) (node (lf 1614019) (lf 1008922871206674472) (lf 1614019) (lf 1614019)) (node (lf 893029) (lf 138554572243056) (lf 893029) (lf 893029)) (node (lf 2105473) (lf 747674507178983436) (lf 2105473) (lf 2105473))) (node (node (lf 3288702989) (lf 14362632278) (lf 882808886963765308) (lf 3288702989)) (node (lf 8781650092016033906830) (lf 1116987273641525292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 936853735786283028) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211569) (lf 81369766428692) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11745222795) (lf 3342701) (lf 8560172046994641551398) (lf 11745222795)) (node (lf 101717107957927) (lf 9150449837458353291292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951430) (lf 138550679928886) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117027414004498644) (lf 936853737799548978) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 51129237020685) (lf 105564055535656) (lf 882806686598234160) (lf 51129237020685)) (node (lf 8389140541) (lf 963870381587218472) (lf 8389140541) (lf 8389140541)) (node (lf 778331) (lf 963883575726948424) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 122608834773062) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10847144907794660253702) (lf 981884785264377910) (lf 8560136024794692288562) (lf 10847144907794660253702)) (node (lf 56630151028807) (lf 1117024657037197352) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040927463) (lf 9150566962934502342742) (lf 16040927463) (lf 16040927463)) (node (lf 17249018081) (lf 76971719917580) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433647) (lf 963886881576763476) (lf 1044938474623008828) (lf 1433647)) (node (lf 50033618214931) (lf 8043735273822407524396) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194287) (lf 1004400584578973734) (lf 16175194287) (lf 16175194287)) (node (lf 3375425) (lf 828743701202665492) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 909808494495481876) (lf 1597579)) (node (lf 35737416622121) (lf 1080987068958376032) (lf 1062957271447437380) (lf 35737416622121)) (node (lf 48933972369477) (lf 8264979110216524578862) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107217) (lf 1004410480452206634) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161436819) (lf 3416479) (lf 1044928579018031146) (lf 14161436819)) (node (lf 8120705081) (lf 8855364982673246896156) (lf 8120705081) (lf 8120705081)) (node (lf 51133398212635) (lf 131953878499386) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528305946681) (lf 1004417078461595704) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 990895282651873428) (lf 138549404860456) (lf 936856480001851440) (lf 990895282651873428)) (node (lf 1135012671898730652) (lf 1008911876090232872) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843877) (lf 1135039055815114824) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 1044957723055947856) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 32438747504683) (lf 12886237248) (lf 7231970454783723536440) (lf 32438747504683)) (node (lf 57730333810761) (lf 8264961094718503436332) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803301) (lf 1004406080392364044) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178773) (lf 8707709956493916209164) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033517067) (lf 3227987) (lf 801731996492890150) (lf 5033517067)) (node (lf 133602945163411) (lf 1116978477548240924) (lf 9002956974950468698186) (lf 133602945163411)) (node (lf 51132995510293) (lf 119858445107246) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 103360468844592) (lf 16577896691) (lf 16577896691))) (node (node (lf 1761431) (lf 878296495806578716) (lf 846770194340085802) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 864785690750451752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 119859653066816) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 105015977639996) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1826971) (lf 963864889196724268) (lf 114355115524144) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 14630469672) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 123159664394326) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 134153237332056) (lf 2105535) (lf 2105535))) (node (node (lf 8633913990596238000266) (lf 117660831105096) (lf 909828285704781880) (lf 8633913990596238000266)) (node (lf 61028197556295) (lf 7896071249239915102252) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 105013292957716) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 747678905225494548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9887652997285959254020) (lf 3514795) (lf 6936804525309719674918) (lf 9887652997285959254020)) (node (lf 958521) (lf 8855256896282189807644) (lf 1099005860212703320) (lf 958521)) (node (lf 1098995421161226388) (lf 7896071254737473241142) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566549) (lf 129755190755376) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537361547) (lf 1080953531236483100) (lf 1098971775352111146) (lf 10537361547)) (node (lf 4362575931) (lf 954858784151683112) (lf 4362575931) (lf 4362575931)) (node (lf 139103322218709) (lf 9298167925027583557696) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846315739) (lf 1004423676336767044) (lf 16846315739) (lf 16846315739))) (node (node (lf 335877) (lf 1008901984982138926) (lf 1099005860212703280) (lf 335877)) (node (lf 1613893) (lf 981902372551442472) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 8265096221399022469198) (lf 15906709733) (lf 15906709733)) (node (lf 8658067521) (lf 6936741460621285212172) (lf 8658067521) (lf 8658067521))) (node (node (lf 7315365933) (lf 15033983072) (lf 9002893916859104002108) (lf 7315365933)) (node (lf 62128917192783) (lf 117659287601196) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 105013293285396) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424565) (lf 1098959680723877908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 14026924173) (lf 3457393) (lf 8560235097389424853030) (lf 14026924173)) (node (lf 135802102669479) (lf 954848888547246108) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 9150539923744552026166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 122607492595762) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280084) (lf 1335336) (lf 945857082320945200) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 1135007169977434152) (lf 4094009373) (lf 4094009373)) (node (lf 1827035) (lf 1008922871206674504) (lf 1827035) (lf 1827035)) (node (lf 139105067245789) (lf 1044957722384859206) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1035927981531652258) (lf 1080963977066709046) (lf 7674728338052042227762) (lf 1035927981531652258)) (node (lf 98531217821732469624815622) (lf 6862972516317008347180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 9298276023513268551766) (lf 16040911047) (lf 16040911047)) (node (lf 17248821441) (lf 6789203536828359393292) (lf 17248821441) (lf 17248821441))) (node (node (lf 61026049810471) (lf 1008922877850550356) (lf 8707908141265799938108) (lf 61026049810471)) (node (lf 120410953392339) (lf 9298113870836938735660) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911023) (lf 1004410480183771174) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 7674692292762348781588) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1409392645) (lf 3244363) (lf 8117513229723985657876) (lf 1409392645)) (node (lf 62125695672361) (lf 1117024662070427760) (lf 9003074065242245660740) (lf 62125695672361)) (node (lf 64327672045651) (lf 7822284274044454305838) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419347153) (lf 105014769680426) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981046450943836164) (lf 3359103) (lf 801734198066298922) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 8043744272225569259548) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439131) (lf 12885491776) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950812216) (lf 122607895248952) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270359) (lf 819749701120606252) (lf 1062957271447273520) (lf 270359)) (node (lf 1564735) (lf 589864) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 119860592590926) (lf 942187) (lf 942187)) (node (lf 9445872510601273245884) (lf 122609640079442) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 102816082665643) (lf 963875884313002048) (lf 8560136028093227171896) (lf 102816082665643)) (node (lf 50033081278475) (lf 7084387488397454164012) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355080093924) (lf 1004413776973873164) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211543) (lf 8560172032700990390284) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13624254603) (lf 3424599) (lf 936839987327270950) (lf 13624254603)) (node (lf 1089971177395601554) (lf 6862963500321660567580) (lf 1044949469739286608) (lf 1089971177395601554)) (node (lf 134705007206611) (lf 8855364992568851546158) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880275) (lf 108864469516336) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237141) (lf 837759151358033948) (lf 8707746001783609655338) (lf 1237141)) (node (lf 103916399583387) (lf 954857684640038952) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 138551351017536) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410180968632) (lf 1044957721713770556) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1564815) (lf 1008913530458210348) (lf 1098992666072973360) (lf 1564815)) (node (lf 106115624304824) (lf 16912449576) (lf 106115624304824) (lf 106115624304824)) (node (lf 1597603) (lf 123159932829786) (lf 1597603) (lf 1597603)) (node (lf 2056383) (lf 1099000919389798492) (lf 2056383) (lf 2056383))) (node (node (lf 33538393350187) (lf 131954482479176) (lf 990893079266000952) (lf 33538393350187)) (node (lf 114912858300615) (lf 9298023798844391161900) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 860288693830090772) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 7305676346494193844244) (lf 3162411) (lf 3162411)))) (node (node (node (lf 95118293049483) (lf 3309923) (lf 828753596807315494) (lf 95118293049483)) (node (lf 7852236821) (lf 8264979100320919928860) (lf 7852236821) (lf 7852236821)) (node (lf 65426915254355) (lf 954863182198407222) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664576213) (lf 860288695843356722) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698111123) (lf 94568939094056) (lf 882803388063301680) (lf 14698111123)) (node (lf 4094124077) (lf 1116988373152940072) (lf 4094124077) (lf 4094124077)) (node (lf 1135030266232520916) (lf 14227767368) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846119099) (lf 1062972120760156228) (lf 16846119099) (lf 16846119099))) (node (node (lf 1368103) (lf 864791194952532022) (lf 7305739413381651562546) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1135024762163740712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 9150548947436481200212) (lf 15906676933) (lf 15906676933)) (node (lf 8657969249) (lf 765688908372852748) (lf 8657969249) (lf 8657969249))) (node (node (lf 130304812884139) (lf 16644595832) (lf 8707755018878469062716) (lf 130304812884139)) (node (lf 132506252353743) (lf 136350985551916) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135039063399366828) (lf 1044940126843371540) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3506487) (lf 7674647256766074994708) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204243) (lf 3178869) (lf 8560280133385698639910) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1080949679992668188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 864793387868880954) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 1062954527366152242) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 116559171977256) (lf 1062950674377408560) (lf 86322065875085)) (node (lf 106115557187757) (lf 927843783054671912) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555800657) (lf 981902372551442504) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105067049149) (lf 1099000917913403462) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3288670247) (lf 107214866546746) (lf 891810588660383794) (lf 3288670247)) (node (lf 126457663250626) (lf 7600842279266732589100) (lf 126457663250626) (lf 126457663250626)) (node (lf 15503777959) (lf 122608700391487) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 7305739392490930634764) (lf 3219847) (lf 3219847))) (node (node (lf 96218744414351) (lf 1135023667417153620) (lf 8560181070686570725444) (lf 96218744414351)) (node (lf 133604958691475) (lf 9298122878036193493036) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129856946281) (lf 122606687289382) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 8707709960891962720276) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 8117450179329202356244) (lf 155653)) (node (lf 1071961176664260774) (lf 1117010366271782998) (lf 9002947964452679057476) (lf 1071961176664260774)) (node (lf 8929206034056162730178) (lf 9150593961442522431532) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991999184976) (lf 1099000915765919782) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10403094675) (lf 3449251) (lf 846770192460939306) (lf 10403094675)) (node (lf 4362543159) (lf 117658213859356) (lf 4362543159) (lf 4362543159)) (node (lf 66526426865737) (lf 9298023806540972556346) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 1004406083345154104) (lf 16577781975) (lf 16577781975))) (node (node (lf 121508719730843) (lf 119859854393384) (lf 936852081955274800) (lf 121508719730843)) (node (lf 139100906021021) (lf 1116994970222805032) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095537184) (lf 1008926169741606984) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224653501) (lf 1004423676739420234) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 57728185999399) (lf 1008908582051905594) (lf 990889780731117618) (lf 57728185999399)) (node (lf 57729259987013) (lf 9150368781461153497132) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 105012756086796) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326211) (lf 7231970430594467725324) (lf 3326211) (lf 3326211)))) (node (node (node (lf 565253) (lf 3440975) (lf 1062930883168370708) (lf 565253)) (node (lf 11216124835161333661736) (lf 837755296490520604) (lf 9002947965552190685254) (lf 11216124835161333661736)) (node (lf 51133264076869) (lf 9298023799943902789678) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731837136) (lf 1062972119015325738) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1237015) (lf 3506559) (lf 828755795830571050) (lf 1237015)) (node (lf 33539064487979) (lf 9150566931048665137180) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 1008911876090298432) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554745) (lf 1098983324787834936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 778267) (lf 94568939323436) (lf 1044943972181000240) (lf 778267)) (node (lf 1581247) (lf 123151745351720) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 117661971955796) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 1099000918718709842) (lf 1007727) (lf 1007727))) (node (node (lf 102816082649227) (lf 1135012670153392192) (lf 882806687940509752) (lf 102816082649227)) (node (lf 1053962173398212802) (lf 8855274919476792344620) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960491) (lf 1044957718492545036) (lf 7449960491) (lf 7449960491)) (node (lf 3490079) (lf 936825694213242892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624500363) (lf 3490139) (lf 1098969576328527910) (lf 13624500363)) (node (lf 499763) (lf 8264916049926136627228) (lf 1044950569250914386) (lf 499763)) (node (lf 134705007206597) (lf 8855446057362144362542) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 122609640030256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378259) (lf 10940022812) (lf 936842186887659562) (lf 1946378259)) (node (lf 138001260044443) (lf 1135001672419213352) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 8265096213702441074752) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255332411) (lf 1004411581708681284) (lf 8255332411) (lf 8255332411))) (node (node (lf 6510092321) (lf 878304193596047406) (lf 120952453791792) (lf 6510092321)) (node (lf 581699) (lf 1117005965339246632) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 136354475212896) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 6936642381429482881036) (lf 1958079) (lf 1958079))) (node (node (lf 7315234859) (lf 13826023502) (lf 7305793462074738245692) (lf 7315234859)) (node (lf 8191291231262545068174) (lf 981879282807144492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 1004410478975811604) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408175) (lf 882786895388868628) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1171595) (lf 3342697) (lf 8560136018197622521894) (lf 1171595)) (node (lf 93696104730989123407855654) (lf 8043645193033766928412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 113261912113206) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513108) (lf 1004410480989077554) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 100060054863912) (lf 1044932977064558640) (lf 1286173)) (node (lf 68723570860061) (lf 12214255656) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 16643981384) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727329235005) (lf 1004417079401119814) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 56628003266567) (lf 927848737836482614) (lf 7231970451485188653106) (lf 56628003266567)) (node (lf 125358554259650) (lf 1080987063388209192) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274535) (lf 9150666041026793046100) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 846753699786522636) (lf 17249050849) (lf 17249050849))) (node (node (lf 129753983303820) (lf 1008919577168183374) (lf 9002947960054632546364) (lf 129753983303820)) (node (lf 1728595) (lf 9150512896649229615148) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 1099000914557960212) (lf 16175194347) (lf 16175194347)) (node (lf 3506491) (lf 6936804515414115024916) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 9518817189505810874372) (lf 3293511) (lf 891794095985967124) (lf 9518817189505810874372)) (node (lf 26941189365801) (lf 1117012567442522202) (lf 9002956971651933814852) (lf 26941189365801)) (node (lf 8929206034056095482002) (lf 9298276000423524368428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991730552880) (lf 1004403883382341674) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161207443) (lf 3219847) (lf 936842186350526506) (lf 14161207443)) (node (lf 66524816023607) (lf 136349911810076) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 113262180548666) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 1004411580903374904) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730829) (lf 131954482479144) (lf 1062952873400696880) (lf 121508719730829)) (node (lf 139100905906333) (lf 927847081589604392) (lf 139100905906333) (lf 139100905906333)) (node (lf 140752589668572) (lf 1117015860944044104) (lf 140752589668572) (lf 140752589668572)) (node (lf 139104664395965) (lf 1004418179583852624) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57728186064937) (lf 1135009371618508858) (lf 8560280139982768406578) (lf 57728186064937)) (node (lf 48933703852101) (lf 819749695013699628) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807456308923179341512744) (lf 860288693293219852) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260685) (lf 7748479264659274694668) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138699) (lf 3211601) (lf 9003056024455457079316) (lf 1138699)) (node (lf 7718002739) (lf 963856087935942684) (lf 9003002008747719229510) (lf 7718002739)) (node (lf 48933972254741) (lf 1008901980485648430) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679251) (lf 105015708942384) (lf 7852679251) (lf 7852679251))) (node (node (lf 10256777044238822162438) (lf 89620666974236) (lf 7305757423382114566186) (lf 10256777044238822162438)) (node (lf 94902964506261946789871642) (lf 783720896249823272) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029609626) (lf 113262583201856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 1004411581171810364) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269911) (lf 927836092177694764) (lf 990902974870536240) (lf 1269911)) (node (lf 1581121) (lf 13825065000) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 136353669906516) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 127558314950744) (lf 2105591) (lf 2105591))) (node (node (lf 6862972516324592599178) (lf 116559171977288) (lf 891813887195267128) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 105564659515436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 1004393986301149204) (lf 15906726091) (lf 15906726091)) (node (lf 3227941) (lf 1044912086343942156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1206980094170578948) (lf 3440993) (lf 8117369124431514189862) (lf 1206980094170578948)) (node (lf 7852154901) (lf 95667980976156) (lf 1044956066809086040) (lf 7852154901)) (node (lf 1098999269653364932) (lf 864791188845625398) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389599349) (lf 122610311200816) (lf 8389599349) (lf 8389599349))) (node (node (lf 3959644179) (lf 963877533110681628) (lf 990885382684606506) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 95662343831592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766869) (lf 9298122889031309770816) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599019) (lf 945863686705791044) (lf 16980599019) (lf 16980599019))) (node (node (lf 368681) (lf 13087653934) (lf 1044956066809086000) (lf 368681)) (node (lf 1630403) (lf 1080980466318344232) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 138555109113976) (lf 7852564549) (lf 7852564549)) (node (lf 8658067577) (lf 8707610877302113878028) (lf 8658067577) (lf 8658067577))) (node (node (lf 7315267629) (lf 14362894422) (lf 8117450201319434911804) (lf 7315267629)) (node (lf 1712209) (lf 1135001672419442732) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 1004417076045676564) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244337) (lf 990873288056373268) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13892706443) (lf 3285391) (lf 8560181054193896308774) (lf 13892706443)) (node (lf 101717107957911) (lf 9298023790048298139676) (lf 101717107957911) (lf 101717107957911)) (node (lf 999917328870719638) (lf 7822347328837284118582) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135041812513980628) (lf 1004417078058942514) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51131384569877) (lf 107215269134376) (lf 891813885987192880) (lf 51131384569877)) (node (lf 35738221912093) (lf 1008906378532012072) (lf 35738221912093) (lf 35738221912093)) (node (lf 778327) (lf 1117005965339246664) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 990900782491205702) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10847144912192706764806) (lf 981891933365026870) (lf 8707709977384637136946) (lf 10847144912192706764806)) (node (lf 47833655336967) (lf 1135039055815114792) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577798375) (lf 8855446079352376918102) (lf 16577798375) (lf 16577798375)) (node (lf 17249018049) (lf 990868890009862156) (lf 17249018049) (lf 17249018049))) (node (node (lf 26941189349415) (lf 981901277938794580) (lf 1062952873400926268) (lf 26941189349415)) (node (lf 102158438020456222141603906) (lf 8265096202707324796972) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943823) (lf 860288695038050342) (lf 16040943823) (lf 16040943823)) (node (lf 3408193) (lf 8560117993903508357140) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 936830092259754004) (lf 1335443)) (node (lf 62125695688745) (lf 1117015863829921888) (lf 1098986069003272260) (lf 62125695688745)) (node (lf 64327403610195) (lf 864786790799114286) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192074449) (lf 1004411579963850794) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 1062942977795948586) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 9150512887853136592924) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961242) (lf 138550948364346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 945860937456959544) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 990895282651873420) (lf 138551552344104) (lf 107758045659184) (lf 990895282651873420)) (node (lf 9298023808194401632412) (lf 1080969471201902632) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 876645) (lf 1135043453861691464) (lf 876645) (lf 876645)) (node (lf 9445872513900345000124) (lf 1062972121565462608) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10994736881380318609451) (lf 13087801408) (lf 7305757431078695960632) (lf 10994736881380318609451)) (node (lf 12101532535098593321030) (lf 8855256905078282829868) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1117024664621465828) (lf 882810539720867852) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227925) (lf 9002857861673805905932) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9597722763) (lf 3277139) (lf 828753594659766310) (lf 9597722763)) (node (lf 133603213598867) (lf 1134992876326158364) (lf 990902974870650954) (lf 133603213598867)) (node (lf 64327672045589) (lf 123156980039726) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 122608163455024) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 878297595318222876) (lf 8560136020396645777450) (lf 12282159251)) (node (lf 103916399648939) (lf 94562832187432) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 123158187999296) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284664) (lf 122608163684412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237135) (lf 963877534184423468) (lf 990906273405468720) (lf 1237135)) (node (lf 96718788228421268288176160) (lf 15033172008) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925283) (lf 131955757547606) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 134155384815704) (lf 2056439) (lf 2056439))) (node (node (lf 8633913991695749628042) (lf 123156241842248) (lf 936849883469054008) (lf 8633913991695749628042)) (node (lf 43435743043599) (lf 8265006130714777223212) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250155) (lf 122605479002132) (lf 16846250155) (lf 16846250155)) (node (lf 3211559) (lf 6936723450620822208532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1206988891270258692) (lf 3539297) (lf 7231952430489609371686) (lf 1206988891270258692)) (node (lf 7852204053) (lf 7084387479601361141788) (lf 9003056064037875679324) (lf 7852204053)) (node (lf 9003002017000365523092) (lf 9150449851752004452406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187077582389332) (lf 129757338239024) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12550643867) (lf 1116999920441557020) (lf 8707908131370195288106) (lf 12550643867)) (node (lf 35738222026797) (lf 963865983540641832) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890928797) (lf 9150666030031676768320) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846315707) (lf 1044942878508122180) (lf 16846315707) (lf 16846315707))) (node (node (lf 368645) (lf 1008913530592428078) (lf 1099008059235991600) (lf 368645)) (node (lf 11953940565910847266882) (lf 1008923970718318632) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443580645) (lf 8855392031758801862734) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 7231889365801174908940) (lf 8658034801) (lf 8658034801))) (node (node (lf 7315234829) (lf 16107462768) (lf 7674737350748855124028) (lf 7315234829)) (node (lf 62128917192777) (lf 119858310889516) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218402152620) (lf 122605479329812) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359031) (lf 6936777493816350752788) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1712271) (lf 3482023) (lf 990883183661350950) (lf 1712271)) (node (lf 100617327796375) (lf 963856087936204828) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 9150566945342316298294) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 1004423675128807474) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280076) (lf 1597480) (lf 101160975794224) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 864793387331960872) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 1080980466318344264) (lf 1827031) (lf 1827031)) (node (lf 139105067245757) (lf 1062958376529264710) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 126455515504802) (lf 1135007172595253302) (lf 882803389405626418) (lf 126455515504802)) (node (lf 127008023109831) (lf 7084333445201925619756) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 9150666047623862812768) (lf 16040911015) (lf 16040911015)) (node (lf 9482761497348356702400) (lf 6936777489418304241676) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 91277957943850287122169870) (lf 1080980471888609364) (lf 9003056046445689634876) (lf 91277957943850287122169870)) (node (lf 133605092925651) (lf 8265105209906579554348) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040714415) (lf 1004411579695415334) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 7748479269057321205780) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 106501) (lf 3260747) (lf 8707809040083765051412) (lf 106501)) (node (lf 62126769446957) (lf 1135043458626453624) (lf 909835982286176326) (lf 62126769446957)) (node (lf 51132995624981) (lf 7896071250339426730030) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419314385) (lf 122606955724842) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537312403) (lf 3383707) (lf 8707664936990316838954) (lf 10537312403)) (node (lf 16711622839) (lf 8265105201110486532124) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 927847081589669952) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643491687329514818043960) (lf 1004423675531460664) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 270351) (lf 878301994438541356) (lf 1098986069003108400) (lf 270351)) (node (lf 532543) (lf 113254932742184) (lf 532543) (lf 532543)) (node (lf 13060808272824844976194) (lf 123159127523406) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1056891) (lf 990907379560972370) (lf 1056891) (lf 1056891))) (node (node (lf 96218878664843) (lf 1008911880586788928) (lf 8707709980683172020280) (lf 96218878664843)) (node (lf 12175328513094792527882) (lf 837764093523214380) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136355549880550) (lf 1004418175020449804) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391773) (lf 891789697939456012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476787339) (lf 3490135) (lf 91265371078694) (lf 11476787339)) (node (lf 1089973376418857106) (lf 774704902646890524) (lf 1062963868517204048) (lf 1089973376418857106)) (node (lf 121510330785941) (lf 9150512897748741242926) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880243) (lf 122608834625584) (lf 16577880243) (lf 16577880243))) (node (node (lf 1515671) (lf 878304192388087836) (lf 7674737340853250474026) (lf 1515671)) (node (lf 138001394393259) (lf 963864884028997672) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 8265069192104676802624) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 1062954528037240892) (lf 2056315) (lf 2056315))) (node (node (lf 1826959) (lf 1080958479508570156) (lf 115454627168304) (lf 1826959)) (node (lf 1153027620231151800) (lf 954876376337989672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 131956025983066) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 1062977070374420584) (lf 2023663) (lf 2023663))) (node (node (lf 26941055131661) (lf 136350381572168) (lf 1044936275599753272) (lf 26941055131661)) (node (lf 114912858300559) (lf 11543314476) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 1004403881905946644) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195179) (lf 7748398204264028389396) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11611119757) (lf 3178857) (lf 8560118003799113007142) (lf 11611119757)) (node (lf 958485) (lf 9150422815860589019164) (lf 958485) (lf 958485)) (node (lf 65426915254343) (lf 963870381587365942) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028069) (lf 1004403883919212594) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627467) (lf 107213926793256) (lf 891810587452260400) (lf 12550627467)) (node (lf 4094124061) (lf 1135002771930857512) (lf 4094124061) (lf 4094124061)) (node (lf 1008927827197329564) (lf 14362001480) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9298289549712696230074) (lf 1098986074036666436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 30239724216359) (lf 100066497462326) (lf 7748461271151486107698) (lf 30239724216359)) (node (lf 11953940565910645915652) (lf 1008926169741606952) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 8265123246295321624660) (lf 16443547845) (lf 16443547845)) (node (lf 8657969217) (lf 8560054939110678544396) (lf 8657969217) (lf 8657969217))) (node (node (lf 130303739125901) (lf 16912769148) (lf 7748542341442337062972) (lf 130303739125901)) (node (lf 15101206735) (lf 138550008840236) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 1044957719029415956) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 7748434233061047418900) (lf 3522871) (lf 3522871)))) (node (node (node (lf 3422724115) (lf 3277173) (lf 9003001991155533185062) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 1116978477548503068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 105565599039546) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 1062972119552196658) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186389) (lf 116561319460904) (lf 1098979471933243440) (lf 103914386186389)) (node (lf 106115557187741) (lf 954865381221548072) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010313305) (lf 1008923970718318664) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304224719085) (lf 1004417079669555274) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825541159) (lf 12483584058) (lf 9002902918560800620594) (lf 3825541159)) (node (lf 126458200121538) (lf 7822203208151649861676) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266164902) (lf 122609103093823) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 7748461250260765179916) (lf 3252619) (lf 3252619))) (node (node (lf 131403384971431) (lf 981902379597906006) (lf 9002902928456405270596) (lf 131403384971431)) (node (lf 133605361377491) (lf 8265123224305089069100) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695761) (lf 1004423674323501094) (lf 62129722695761) (lf 62129722695761)) (node (lf 3227973) (lf 9002857866071852417044) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 8707745989688981749780) (lf 548869)) (node (lf 1071961176664260750) (lf 1117010368419266646) (lf 945863679793578052) (lf 1071961176664260750)) (node (lf 8043744303020015894674) (lf 9298167914032467279916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991999184944) (lf 105014769352746) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013707411) (lf 3506553) (lf 882798990016774186) (lf 12013707411)) (node (lf 3825655849) (lf 119857237147676) (lf 3825655849) (lf 3825655849)) (node (lf 66526963769417) (lf 12482838586) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 882810542673657912) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 123156241842216) (lf 103359999082544) (lf 103914386137229)) (node (lf 106115557073053) (lf 1135009369000722472) (lf 106115557073053) (lf 106115557073053)) (node (lf 106390194929471084095471648) (lf 1080983764853276744) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224522429) (lf 1044957722653294666) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3825606697) (lf 1008913531397734458) (lf 1044932977064869938) (lf 3825606697)) (node (lf 48933703852103) (lf 9297942734051098345516) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 122604942131212) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178765) (lf 7305757406889440149516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 1098959680724205588) (lf 2617368583)) (node (lf 1466419) (lf 864776894657396764) (lf 945864779305205830) (lf 1466419)) (node (lf 64327672078421) (lf 11677532206) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731804368) (lf 1099000916034355242) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3691175955) (lf 3539327) (lf 8707691958588081111082) (lf 3691175955)) (node (lf 67624059232299) (lf 9298140883638609985564) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675210) (lf 1080969471201968192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 1099000916973879352) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 188431) (lf 107213927022636) (lf 1062958370958917680) (lf 188431)) (node (lf 1564859) (lf 131948912115752) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 119860995244116) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 120959097602136) (lf 974959) (lf 974959))) (node (node (lf 129205167055019) (lf 1335368) (lf 8560172056890246201400) (lf 129205167055019)) (node (lf 981897982089117834) (lf 9150422824656682041388) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 1098983321835044876) (lf 7181262891) (lf 7181262891)) (node (lf 3522847) (lf 8707800028486463782924) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7453250302387237781643) (lf 3318163) (lf 6789203551122010554406) (lf 7453250302387237781643)) (node (lf 4094058517) (lf 9150359765465805717532) (lf 1062964968028831826) (lf 4094058517)) (node (lf 121510330671253) (lf 9150593962542034059310) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 12818513968) (lf 2007157) (lf 2007157))) (node (node (lf 1946378251) (lf 13087506460) (lf 8560226092389193351210) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 819750793317302312) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890978005) (lf 8855392024062220468288) (lf 123709890978005) (lf 123709890978005)) (node (lf 8255266875) (lf 909834889686761540) (lf 8255266875) (lf 8255266875))) (node (node (lf 1368227) (lf 864786796906020910) (lf 127550328864816) (lf 1368227)) (node (lf 614467) (lf 1135020364117164072) (lf 614467) (lf 614467)) (node (lf 860261) (lf 138553498501216) (lf 860261) (lf 860261)) (node (lf 1827007) (lf 7305577262904345001996) (lf 1827007) (lf 1827007))) (node (node (lf 59926403964941) (lf 14228414548) (lf 7674728343549600366652) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 1008900880974020652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639725) (lf 1004411578487455764) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440943) (lf 891794094777827348) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1433743) (lf 3178861) (lf 8707709970787567370278) (lf 1433743)) (node (lf 93696104730989123407855638) (lf 8265006121918684200988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 119858981978166) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982863588) (lf 1004411580500721714) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 51129505521685) (lf 107214597963816) (lf 1098976173398310960) (lf 51129505521685)) (node (lf 4362575917) (lf 927841584031383592) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 16912449608) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 1004418178912763974) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 56628540137479) (lf 963870386754863158) (lf 7674692309255023198258) (lf 56628540137479)) (node (lf 1630279) (lf 1117015860944044072) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 9298276022413756923988) (lf 7986798631) (lf 7986798631)) (node (lf 17249050817) (lf 882782497342357516) (lf 17249050817) (lf 17249050817))) (node (node (lf 1062952877763674252) (lf 1008919579315667022) (lf 8707809062073997606972) (lf 1062952877763674252)) (node (lf 50033618231379) (lf 9298086849239174463532) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 1004396186532397094) (lf 16175194343) (lf 16175194343)) (node (lf 3522875) (lf 7231952420594004721684) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 9002902902068126203924) (lf 1204363)) (node (lf 35737416622125) (lf 1135026965952036954) (lf 990899676335767620) (lf 35737416622125)) (node (lf 1744981) (lf 100067235512366) (lf 1744981) (lf 1744981)) (node (lf 111225898279994892218925104) (lf 1004406082405629994) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12013756563) (lf 3375485) (lf 93464394334250) (lf 12013756563)) (node (lf 66524279136297) (lf 138548935098396) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626206978131) (lf 119859250413626) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528306077785) (lf 1004413779926663224) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 846763051944411276) (lf 136350381572136) (lf 1098981670956531760) (lf 846763051944411276)) (node (lf 864795044787617948) (lf 954868679756480552) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1153045214564942032) (lf 1135030259721961544) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104127525053) (lf 122609505861712) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10920940896786848227366) (lf 105564055601216) (lf 9003001997752602951730) (lf 10920940896786848227366)) (node (lf 57729796874309) (lf 100067101294636) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 1004403881369075724) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293453) (lf 846753701665669132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2885787659) (lf 3244369) (lf 765703199339659302) (lf 2885787659)) (node (lf 102816619585683) (lf 1008892084880736284) (lf 8707908146763358076998) (lf 102816619585683)) (node (lf 64327403610133) (lf 1080959575597318190) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 122607894986800) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237139) (lf 107212853018652) (lf 7453331375972059414570) (lf 1237139)) (node (lf 94905178124558541550665770) (lf 819749693805658152) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 116561118134336) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 1004413780195098684) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269903) (lf 954857689941966892) (lf 1062960569982206000) (lf 1269903)) (node (lf 96716463925156082222497824) (lf 14227767336) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892515) (lf 138552693194836) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 129755190755416) (lf 2105583) (lf 2105583))) (node (node (lf 8633913991695816810658) (lf 116561319460936) (lf 8560181064089500958776) (lf 8633913991695816810658)) (node (lf 1695823) (lf 7600923344060025405484) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 860280997248581652) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 1062926485121859596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1206988890263601156) (lf 3473761) (lf 8560090982201348735014) (lf 1206988890263601156)) (node (lf 499769) (lf 8855220867485170778140) (lf 1098999263142838360) (lf 499769)) (node (lf 990909030104334484) (lf 105565330604086) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131093) (lf 127556167467056) (lf 8121131093) (lf 8121131093))) (node (node (lf 6107389979) (lf 981891931620196380) (lf 1044928579018358826) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 11677319208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 8855446067257749012544) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599003) (lf 1004418178778546244) (lf 16980599003) (lf 16980599003))) (node (node (lf 3020234757) (lf 927848737299611694) (lf 1098999263142838320) (lf 3020234757)) (node (lf 1663171) (lf 1117009263874179112) (lf 1663171) (lf 1663171)) (node (lf 958565) (lf 7896161339924160348238) (lf 958565) (lf 958565)) (node (lf 8658067569) (lf 765688905688498188) (lf 8658067569) (lf 8658067569))) (node (node (lf 59926672416781) (lf 14631329882) (lf 8560172059089269456956) (lf 59926672416781)) (node (lf 53331750412361) (lf 113261241024556) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 945860935041040404) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375413) (lf 1044916484390125588) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13892968591) (lf 3375473) (lf 936839987864404006) (lf 13892968591)) (node (lf 135802102669491) (lf 10469572636) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 8265096208204882935862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135043461982748884) (lf 1004418177570586674) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 51131384569869) (lf 10939334696) (lf 909828284765110320) (lf 51131384569869)) (node (lf 68723839311917) (lf 1080963973643681832) (lf 68723839311917) (lf 68723839311917)) (node (lf 778319) (lf 963886874261880904) (lf 778319) (lf 778319)) (node (lf 114852675792886373586534460) (lf 1004423676470984774) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 127005875364007) (lf 1008906383028650038) (lf 9002857882564526833714) (lf 127005875364007)) (node (lf 47834057990151) (lf 1135043453861691432) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 9298167937122211463254) (lf 15638257863) (lf 15638257863)) (node (lf 17248952545) (lf 1044912086343614476) (lf 17248952545) (lf 17248952545))) (node (node (lf 26941189349391) (lf 981901280086278228) (lf 1098981670956761148) (lf 26941189349391)) (node (lf 102158438002440724053245970) (lf 8855392013067104190508) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 1004403883113906214) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 9002839851673342902292) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 9002947938064399990804) (lf 1597587)) (node (lf 62126769446959) (lf 1117015865977405536) (lf 9003002007648207601732) (lf 62126769446959)) (node (lf 48933972369429) (lf 105564793733166) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419347177) (lf 1004413778987139114) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 3506557) (lf 6789203553321033809962) (lf 1220629)) (node (lf 66524816023593) (lf 8043735265026314502172) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 8855446063959214129210) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943320) (lf 1004418177973239864) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 990895282651824268) (lf 783720904101576748) (lf 990899676335603760) (lf 990895282651824268)) (node (lf 1135011022429847708) (lf 1116998268757737512) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876647) (lf 116562057658446) (lf 876647) (lf 876647)) (node (lf 9445872513899808129212) (lf 1098992671106433104) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10994736874783114616842) (lf 927847087293972544) (lf 846777890921480248) (lf 10994736874783114616842)) (node (lf 1663051) (lf 9150404810258172526636) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 1004410478438940684) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277077) (lf 7305793435686459179020) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10403029131) (lf 3359063) (lf 846767993437683750) (lf 10403029131)) (node (lf 837769598262853778) (lf 6420241642551826022428) (lf 1044946171204403274) (lf 837769598262853778)) (node (lf 64327135043605) (lf 131953073193006) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 107764957872176) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 819744752848519196) (lf 8707709972986590625834) (lf 14429642899)) (node (lf 103916399648923) (lf 11543085096) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555816989) (lf 131954281152576) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531563521933496) (lf 1004423675799896124) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1564823) (lf 981879287706239020) (lf 1044949469739221040) (lf 1564823)) (node (lf 96718788228421268019740704) (lf 16107044904) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990851) (lf 136353804124246) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 1044957723861254236) (lf 2056431) (lf 2056431))) (node (node (lf 1417261) (lf 123158389325896) (lf 945857082723811384) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 8855301941074556616748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 860285395295158292) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 765693303735009300) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10537246859) (lf 3162467) (lf 7305739406784581795878) (lf 10537246859)) (node (lf 499733) (lf 837755297430192156) (lf 499733) (lf 499733)) (node (lf 1098999269653250196) (lf 9298023804341949300790) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028083) (lf 134153237332016) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698127515) (lf 1134996726765027356) (lf 828760191729549360) (lf 14698127515)) (node (lf 35738222026781) (lf 1008901980485435432) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 9298239982621621616704) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250203) (lf 1044957722250641476) (lf 16846250203) (lf 16846250203))) (node (node (lf 827437) (lf 1116999921649516590) (lf 6936804531906789441586) (lf 827437)) (node (lf 11953868501719538221060) (lf 1080981565829988392) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638241477) (lf 9150593980134220103758) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 7305676342096147333132) (lf 8658034785) (lf 8658034785))) (node (node (lf 59927477723149) (lf 16107724912) (lf 891816086218522684) (lf 59927477723149)) (node (lf 1513262256791076936) (lf 123156845821996) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1135039063399415980) (lf 990896931314827284) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3408183) (lf 7231925398996240449556) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1712269) (lf 3506545) (lf 1044926379995103270) (lf 1712269)) (node (lf 135801968418983) (lf 981870486714122268) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603593) (lf 8855446061760190873654) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 1044940128856637490) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663780156267462668) (lf 113260637044776) (lf 990893079265738800) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 102259413696552) (lf 8389107741) (lf 8389107741)) (node (lf 1827023) (lf 1117009263874179144) (lf 1827023) (lf 1827023)) (node (lf 139105067180253) (lf 1062972120894373958) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 126456052375714) (lf 1135014320695902262) (lf 9002893911361545863218) (lf 126456052375714)) (node (lf 1035945575865442498) (lf 783720897994670124) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 9298240000213807661152) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 8707664920497642422284) (lf 3162371) (lf 3162371))) (node (node (lf 91277957943850287122137102) (lf 1117009266760155220) (lf 7674737355146901635140) (lf 91277957943850287122137102)) (node (lf 118211795902611) (lf 8855401020266358947884) (lf 118211795902611) (lf 118211795902611)) (node (lf 8855513644349823500462) (lf 1004413778718703654) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 846758099712180244) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 4630618117) (lf 3293515) (lf 9002956945263654748180) (lf 4630618117)) (node (lf 62126769446953) (lf 774704900767809564) (lf 9002920943954426413126) (lf 62126769446953)) (node (lf 64327135158341) (lf 8265006131814288850990) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464107210014928) (lf 1004423674591936554) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295408787) (lf 3408255) (lf 6936804527508742930474) (lf 14295408787)) (node (lf 16711688377) (lf 9150548916650155622428) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139035) (lf 954868679756546112) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445145505848) (lf 1044940129259290680) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 516129) (lf 837764099630121004) (lf 936857579513495600) (lf 516129)) (node (lf 516155) (lf 116553870278696) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 131955220676686) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 1004423677276291154) (lf 1056887) (lf 1056887))) (node (node (lf 129204361732267) (lf 1080969474624847936) (lf 9002857885863061717048) (lf 129204361732267)) (node (lf 12175328519691862294538) (lf 102266124582956) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136355549880548) (lf 105012756414476) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490077) (lf 8560181039900245147660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13624270987) (lf 3277145) (lf 990883183661023270) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 94568469331996) (lf 1098992666073038928) (lf 8929061901273685835922)) (node (lf 134704470319301) (lf 8265096203806836424750) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 111063492804656) (lf 16846315731) (lf 16846315731))) (node (node (lf 1515669) (lf 864780749122306076) (lf 891806190613872682) (lf 1515669)) (node (lf 138001394393243) (lf 1008900880973791272) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 8855365002464456196160) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 1062972120223285308) (lf 8389615723) (lf 8389615723))) (node (node (lf 999903581216882830) (lf 1116987276527599660) (lf 990907372917112880) (lf 999903581216882830)) (node (lf 140750441922748) (lf 963883575726948392) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 136354072559706) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 1099005865245966440) (lf 2023647) (lf 2023647))) (node (node (lf 59926672416811) (lf 136352529055816) (lf 1062950674377670712) (lf 59926672416811)) (node (lf 131405666967751) (lf 927836086473392172) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429734148749317144620) (lf 860290892853379092) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309867) (lf 801722100888240148) (lf 3309867) (lf 3309867)))) (node (node (node (lf 94568470126730) (lf 3211625) (lf 9002839861568947552294) (lf 94568470126730)) (node (lf 11363716799950966112276) (lf 9297996768450533867548) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 48934106488855) (lf 1008906378532159542) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028053) (lf 860290894866645042) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111115) (lf 95668450738216) (lf 936846584397054000) (lf 14698111115)) (node (lf 8389107771) (lf 837769590141796392) (lf 8389107771) (lf 8389107771)) (node (lf 9298167940976811344028) (lf 14630469704) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2072701) (lf 1099000917779185732) (lf 2072701) (lf 2072701))) (node (node (lf 25841275035655) (lf 107214598111286) (lf 828760193877082162) (lf 25841275035655)) (node (lf 125358554259650) (lf 1080983764853276712) (lf 125358554259650) (lf 125358554259650)) (node (lf 1099008067021611204) (lf 8855419056655101018196) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657838145) (lf 8707628891700623392780) (lf 8657838145) (lf 8657838145))) (node (node (lf 130304812884109) (lf 16913031292) (lf 8707773033276978577468) (lf 130304812884109)) (node (lf 16174948559) (lf 7822347323339725979692) (lf 16174948559) (lf 16174948559)) (node (lf 7584211023) (lf 1062954525352886292) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 801722103438393364) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5570207763) (lf 3252619) (lf 8707908129171172032550) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 1134992876326420508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 7822284280641524072506) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130743) (lf 1098983324385181746) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 117658683621416) (lf 882808885621522480) (lf 121506572230805)) (node (lf 139101174472891) (lf 981886979388424232) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555800609) (lf 1080981565829988424) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304224719069) (lf 1004418179181199434) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7046766631) (lf 13087752250) (lf 936846584934170674) (lf 7046766631)) (node (lf 1035945575865442498) (lf 7895990184446622285868) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 860268902083624972) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 828739303156154380) (lf 3285391) (lf 3285391))) (node (node (lf 131403384971407) (lf 1008923975214694486) (lf 909834882774548548) (lf 131403384971407)) (node (lf 120410953375891) (lf 8855419034664868462636) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722695729) (lf 1044957720237375526) (lf 62129722695729) (lf 62129722695729)) (node (lf 3260741) (lf 7305793440084505690132) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p39213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bac85292d902b207441259197257a457a975c8010f061ebc3fc87790f76156c8d2802d0a4e147c96081c30b4e05fc0cb905b03d605d2968ce991d36010c01f825d25723faa95fc34306b2007c7bf8037257d4b0e292851f06f54a162dd92e7078215fc2af92850afe16ec1e0855f25ce4aac8e091b300763dfc00e92c30f761de43d492d10496457a961d2e72366011485285a30afe16ec1e0855f255600b40cc82a325854ba62ff85bea5cf0f048e085270a4a09741258feb22be021c00c52e584ba092c7f5808722bd1e5e1a192b706ba3fac20f8089236d1dfe3ff877f0f2e026a971c55b004a4692970c2bb027d4b7e1ac85c125bb1ff496dc87f10d14b4e0e9824b25be42921e0c53f0aba46941a1802507824b4c3d7878310020d62969c55d234a009429f92d325b54b1696287baa5a7156440bd1bf039a43d21e0d2dd0aba469401283430ab246fc29f85270a4a148428f838f070a0f048da91ad1fd60dec1d783bb236616849698817214a4b640ac81b703a6092496fc1b3232e0ad48af48178b4200cc0e2839d02b2205c2c2877910ce16fa96ec55d234a00941a1853f25ba122c1ac52dd8ab246fc955855d234a009429f88010f061ebc96dc15925b3062487a52d38f5e1e0c400855d234a00941a1853f25a63fac1e08358a5af01dc8da43c18aba46942aa91bd0a4e149428f8e991d360e3c1c291b5235a0dec1e092d581060062969c7af0f0620043d48779102e15748d28025068615548de853f0a4a147c96991b306b20e3c1c291b5235a0dec1d7839d006201dc7bf52d38aba4694292852125aa4b4c1d552d58aba469401283430a7e0d72969c421086646ec24b91b6a5a3155c8de853f0a4e1494291851f1d323a6c12e81591fd605fc12c808720b608f411d919704ea05d415b801900d604fa967c1d50b7600748e0853f0a4e148c1a183530abe4b3c12e915f1fd60964043823d232e0a8c15a90a5005e168c0cc87bb0ef21fe4433835d0ca61702967c555259b092c8e052c98d1202e413e52bd856a08f2245c48b2366011401d90a51efe070c24591b325921ff43be878b00763dfc95e92cc89174af41a1853f0a3e00b4009848b0ff21ff43bc877d102e215c43492cf237a154c2aa91bf23824aac2d085c1073a19241d7851d06f60dac8d652cfa57a122c3fc8779102e0d0c28f802d00260e148d6837b075e0e742d390a500723dfc96781cb21e94b3e2d390a500723dfc3fe877d0f164b36016804ea57b3a6474d801f00463dfc95d8fea89170d0c29f851f005a004c24591c10ab215548df91bd0b420e1495591ad06f60ebc1ce88170ef21ea443381590b0a16fa245c3430a7e0d7420785230026003c74c8e9b256e107c7f591b70816037c96691ad09164af2966c0130a46003c20580df0812147c74c8e9b06f611a4036813e8917122c1a1802d070a46f42a991bf2556168402792a9073d4b261a1853f0a46004c007803b1efe007c1ae840f259246b41c291bd0aaa4704218841f23764b2e8db849708154b2620785230a3e004c007837b07760e8c8da840b071e46dc8de841f0aaa4702963c817258b222c3fc52c38a460044007855d2382092c11e915ea55707140ea90a500723dfa942c55b237e00b400992ab1fd64b0c7bf81d506c2156c8df85a1068e15748e0853f088e11048dd91b70dc2123494f9285073d4b0e9558feb1d323a6c95dc03725754aae2ae92aaa583007c0e1855102b14afe1a192b71fd63a6474d8359003e4af67bf92bb806a4ae605d813ea56f1534011843706b94ad630b86110e914ace32086db04794ac634480b908dd4abe0a1812b0a0a1e8c44e8848a55b21b43cb52ab84ba4702954c81711161e1a953c6a30d521d22952c5e90c494a8e2f58208a5431f5444e88808a2313c4288529d869e4a72314c57104e205da311c6230e5e18a294fc5a10b814a762db80450751020e0428083027d4a6e2fa83c6a5130cac103471b89ee17d41e547198e321cac38d526d829649b2003c00700064a2294cc4f7078d2036423880ca52f1ca4306889b10df227443752959116205a402c7791009000600092938aca05aa941c34b2505206644587ba900f201c40c529180064a3e2d18196a51b02cc09f48358efe20d242fc0070002158c1b8477b8ef6217a945c55706c5201e3bd8806a51316841ce5287873a207c3df5285902e222c43347b5911a1ed21b1c34b06c54a0e2ae844b06c9080e1958202903f1e0c40f52818f6a22343de47b391161eca2edc0b70031175e2ed85210bad49fe05a8018a4fb02bc00c433f864a0cfa93dc6cf01ae12aa93cc6250aa6189a93bc2fd067d49d63ef889d111d0cd618e83348cdf021c11d46698cde148c3344c5598aa0a4c142829115e1315693a8c55050e2c5a93ac289052a2b82939d2711e9e075484a5271839a072c0dc8f5e98ff0b6c63f526fa4de104421291a2a4df469420c91b6a4db021c31c823aa4d7034c06b83aaa38709648e15263828e14ac1188178a4bf498c935925e9eeb3dd41258f94a4d7094c120916ea4d31ccc39581a10599498e1279262a4c3093c9305267939e0f9c4e652658e661cac06a82caa4bf497c931c259048a458a930c25921f9497e8ab824b233d497692e86010bfa442a92ed10d0c0647ca92dc3d507a2347292cc413084a406a92bc1450665) (ReplayFast.packedGroup 6 0x5240d641b1829206c20d7c149035d129e27984a686c30d2c1b0435f86960d7a1d6c34f07590e9e1a783a6874b0d3c1d2466f829619ba1e2c4f707890f0e27b83c2879313dc1e4427b865209ea13fc32904fd0a061948280880b0d4420242cf864e0b3a164c32705910b1e19382c682f3051c0bc41b3829206ca11bc14b046d08ee0a5823a881b0d44206440786a2101a0b8c14702e10df61a6837c88e713d4239447189ea11c2237c4f508dd09e6194827884fb0ca413e5277864e49da11fc14b047d08e60a58238847b052c11e41b5829206d21bdc34d06f50dde1a6837686f30d341bc43a9869e0ea21d5c34f0755102e1a8840a88d713d4235446d89ea11b219ec32506791436278850c895f13cc25744ab89e612aa254c4f3095112b627984aca4d70d3c935450b89e2142a287c4f10a1d0dfe1a6837ea6b30a749ca535386a24d4a9a1c149268514ee29d9358a56313d4958479782961e5a964c329259118a60a38628840f17ac313417782e205dc2ba8206a74712c422653a18a56199a3dcc8850f7120f6429883c8fb322143ec539f8bd618829cec0d5021d0d962ad8364a737170c2e4853c84031d24100813e86ff15ec1bf539980d600621adc34306b54e5e2968174a72b0ca433f80b104f94e4e274875f0a093db6269850c81d33f3488480e91ed949a606e9268a71f4e3c20a842f085640029c8c2d727194e3e9c78423083e400a9c7d019086e481a204c35108114e36260935aa7170cac03392a2a713050416b80c901e54e1e2119208a6fb037c032813e90731d5c276937d07ce2104421889d1126212441c9317023611929c2c5530b354e0e3ab848309824dac9c0c14326ff215407987a18fee1e829adc14526b54df606786c907ce12529bdc6d1059114262748508a6f3120c23c8b54a6ef15c42cd5375a422408c219924ca6e7179c2f2853ca6e30ca40588278a6df050c26084e90eae4c5c34b936d909a220e4428882a6d713a40a184c10a094da602e8116a6cf15c42cb5365a012485420b920ca6c740ac90b84212495320e39687350e211026321840894d70d441a5845294bb320c5358a5d05aa291a02dc0d300b6043a9b0c7630b9a1c4a9afc4f5263a05dc3428470a6bb44747e98421228510260498408a6b713a43af850525560cd2641cc8317720b5c5d353598a5a05da165c32705951f063f487c0a6af02242055355a6a205da9a9c4f309ea10129a8c5790aea1d22641c2e105da320a9a7c351011210229a6c6d10595205e3b18816a6971d9c19e534986a210229a3c0b104fd44a68949131076244ea0b9c1470ae205ca166c32705994d1619386d105994d0e2db804503654d063a6864d0dd54cfe02e807884130cac104433b864a0cea99ec5450b1d4cee10293398be617bc29e533788b212221abc34306ad4cd60178198a64f071c99343418ee60d02999c7350e561ae2998cd3d1a9612d46a1532f8e9e1baa995c0b308dd4a1e1a385a7250e4caa996c01f26514cae0198198a65315241ae53278a92168c1a1802f003e0664962835c9003211c40053258296022c0bb852b04754c8e2ac870b0ccd1e663f48798a64314a429586dca63f148429186dca63b15ec972531b813203ca98cc5530ae21b2a98bc4830a090f1e27883dd00d20f1a98ac3250ee60cf2989c7670e2d4c463b9833ea61f019c03c530d86164c2e3b3833ea6131d4c1995307868615241ac53058d961d843a45303869a13dc27a837ea6031dcc28852ff8d4e1abc3a452fd8066065a97dcbd70b7a351a90dc54f0a96486a97cc0930819099e1908266a50b0c7494252f784d64b9297ac03b074d4bce27a85db0032034409f52f18fd61f0e44e87c2a5df212c976c8930f3921be3ad84e90bbe0ee4306886f10451b2e36686cb0a7905d60a38174a5d700ec1d452e5828e05da14dc3250eda0a6c1a052d3864a0d0294dc4f700de4a6a967c03b07554ade2748145250a141c955c7f310a3214c4285285828a0cda852c6c9019e0ac2434c3270db2205e2f287488f77197c38a47978c86024c11d47838c6614f433d866a8efb15a401583728ef30104297852d0a5206d4371c0d900310f062f58624832b148c293853f078246f42a98555237e470437192ab04b2465c3c192e504964b4c8af87f90ffa08f43bc877d05460ad43dd8869214a168c0ca85bf042a43d23c1c3c1237a154c40b46e38f5e1e0c40086e30f2e465a371c7af0f0620043d6877d10d20f048de8557234a0d0c01285552382154c8df853f0dc6074c1ae85c1250a16848d94797878246f42ab91a50aaa154c8df92cf1efe0d0c01291c10a7e4adc1ae8feb081e041c3cb80a2a5a70f048de8557234a15542a991bf259e3dfc1a18025238214fc12e825904963fac8cb915f010e041c051840f06b94aae1e091bd0aae469401285552382154c8df853f0a4e14840ac81b7038a4aac96952e787ca113235dc6d10e911ade35d872d0d6d4b8e3b18710a5b306dc02f52cba5b61eb2942c4370862107c7f591bb236e022494252bf8efa21a42df52bd900a1fe2942c5250a46103c20f92ca89171c3c2eb43c1a50a46fc2ad91a525c64b9c1e091c10a7e122c95f88010f061ebc95e8f7f0072429487a92d1831206e40ac52bd8a7e0f048e092e70ab6469424592bf10021e0c3d792e3001e149c29192d12366)) (q (ReplayFast.packedGroup 6 0x5149e054979a8a52566a483d519c9524e06a934ca92318e4335459f819612ec98d459d8b3a147c2cf548f815619dc09587db04cd523604f8018a9170fcc237547ba8f6036c11b54898ab2199aa2fc5f528bd51ee3cb947b0471521e14c866ea90b1dcc28654838b6a06caa40c0a1022551fe36086eca8ab5154079547d9a8a130c546547b8c8212aaa3cc735256609f2a3bc0b504f151d6413884ea8e708a485254678156519aa38c087046d51be3ef90a4a8db02e4238546b8a0a51a698c86eaa8cf13b418f86770452099ca32c7dd11354c963a89324a8c74e64104546186a20d3c254545f80de0822a2ec6392645516e33b8266a7f7194c04c902a90574fec412479b8f3620aaa2cc0db027d515e3d080f4a8ab1e7c3f253e181921b0c9f080f48f3b130c3ce5453833a4a220cdc2fb03354dbe037936ea8a3013ca27c791100551362c7944b8ef61feaa0fc327283d51268f78ff7086e472aa23c5cd0c494ee60a293b8a88b019403c54438eca1442a20c83b109950fe19a80f5287b1e7c3f9543ba7ea0d6a9e8c76527a150e63b185cd0781066e0cd833e81a30064068809d021d5036064940ca86f04fca1ac0d101a60062a19c0d9027d50c60598470a81b0b94a06542f84ea08eaa16c0d5268950ae05080c0a8531cb439a8716a84f014c2e0879110d550960c99084a8471a043a454218bc60edaa0fc6d5059618f631e8748a83b1dc419f541b8bc607d2a0cc77b0f55505e3f988510a11505606482d701e9504e17887530669504639e820aa7cb130c3a885068337066c395872f059a04bc9f2540f8e6e0b32a06c6c30565502e3b7850ea81316bc0d754078aba0d7a7acc1cb1eb14a3627a928ca8071d4ca0154058ee2189aa01c3350dda500643e87eca7ff204c42753fd813a00629fdc83b08cd4f0e3b293c2a7f30fcc99553f7840608242f781b2a7eb1ec440144c9899214329f9c06307714fc636d84aea7df172c29e53ed80b200629f5c0b104f94fa67ac81b91ed108d636a80d9046a0b3a9f1c5e1042e4f8a9f3c06727cb066c94453e3a7924ebc30553e18dda1e863d08898a7bf033c36482b2a7bb06d40f253db80ce4cfa992d3250a0d4f6608c82b2a7af0f849eac76f0a214f4e2b88174a7a3135c287535d8bd201a4313927926ba0f229e7c0d709594f362bd837ca7971c2c22b472181420442307c73d08e1182630787210c114f260a093c78eba0cd29e2c06725114f0e26b850ca7831d7c19a53bf81d63f3a9ded2ef01e94eee033937ca7731d7c19a93b7a556141a9dac0b101814ece439860ca76300ec02f53af8fea21e29d6c7770ff14eae1b48394a753032c36083e709294e9e033819b26fb17ac944536f8bea4a229b2c5e303ed4d7e2b892e4a6bb15bc2cd5355a71e4d729a3c55706bd4cee41a87fea6531b0424a53258dda4c6643e884a86830c941a0531790021e8a984c7a71091165e2a98596a5fb04ac42c52df8bd20f22968c2b30fce215295bc0930c8608f2957c67704d108061958200a50f13a4957525786864b7a0bbc14702ed20e633988389edb0ca49a348a786564cea452c14726a9228e241936e9143051c9af489fa71e4d9244ec757262d224e18e92b690df0f4c437489189e23db240bc4f326f91b363668816911b00cc943488b81624c92442c147263121fe18e930890eb0d0c99448538b4e4bf2423c7710c491eee3b087ba908b151c9684337863a0cda0fac32303e9141e274850686e70d141b94269864209a20fbc32303ed0e761a3839c84cb0c8413242af863e0aba0fcc32303f11fde18e925686670c741994331863a0cc2197c31d065d0d661a1835886ab0d0c1aa435d86860d721f7c34907dd0dc61a2837087db0d241f643b789de0eda3cdc7f70f351fd63fb87f48fcf1fdc3f347dd8fee1f72095c85302551e7e429879e9053214c414481590a621123f4c853102900363f4800c8f631fa43d847918fd21e423c0c8470f011e3e423878e90e721d4439482790ea209a409c87510251f4e44287d29077221441d4811910a204243ec8931121210e44988428fc3224c3f047d191261f423d3c89d0f4d1e1644e8784908322744204837913a20da411c89d10451f7e44e87de8fab22743ea486d90da21f241fc86d107d20be43f882e903721fc40d47cd90fe1f323c5c87f0f1502b644680ac905b223441647cb911a1f2a3d2c88b0f491dde44587769063222c418472991461ca244dc8a70e51216e44f872890b32294394485791421ca23d3c89b0e51147642c851c8f4b215c28e47a390b61472095c7a502551e6e3d3812a8f0b1e8c09540ad8f3602b2006c78500191e063c0800c8eef1ddc006479d828613a4283884b11261e7406480f311221b0c3758849113a1f7c12682b0a74b111c1af42ad863e0ab2158c31f05610ace18f82b2892b13ac24a446389da118a232c4ed08c9119e2768466877313bc1dc439f868e0e7a1f8c34907e1141627485048a0313a4280450389d2140a92cc42d24b10d961a58364a72705149c9537b864e4dea9a5c32526954cae27a932aa69b0c9c9a6535786a24d5a9cac57b25ed4a163af9284a5eb0d3c97a52f98c864be2967c34f259d4ace0a592b2a14b0c7c85252eb869e4baa3bec3450ef94a8e19592a2a4f7134493d420586560812105c32b04150f2e27b83ca835b) (q (ReplayFast.packedGroup 6 0x12ac532489d89d212fc325889d26da1a6a538ca93298629c2ad3c43f06bd56963b486b88d771d8c35d55a3a89616320c2c3910a8a1a540c2858eab4300ac0b5559f8b32166c2f492feab3b15c497b416d82fe05b2ab9c0312ae5566e3f082b0ab3315bc1bd478da55a1e32acbc3ef00120dcaacac5a7005e070c1cf88210f22013aac8c3e509625642ac9c6cf094d5646253848d1a4d563e2d781db0bb156362d785d4ab1716b41d455898a5205d2abec5b7075550662a0956f28320562abdc031009d55e626d80d709c954be06b84aea96700c42d0839ca87f00c4029533b8b46071c99a4e7f84d608ea73dc0b308d939de34494b28f9b068406e82c6844305ac11087b78f9a1eda6c6c00f00bd36266c48241017e3632704d33b06b9378e0bd81589b7f0c9c192810b2af936be0ef8327064a54ba6bfcd7f1b4e398c1248dc29aff36fc6d38daf1afe369c1248d889b5f36bcabd8daf1bc610cc7044de39b5e09246eb95891bc610ac6e94e09884a374a6dbc141287d36be6dd8db71b5e36ec1248e089b770764a914db79cee36ec6db825d1cfd39de6dd824b0492378a6ddc551004a0c9c1928e771b6e0d7440187b11b7606dc0e283110e16377a73bce7704920c9c19295791cf5397e0408e5e9b7715440128dab06520c940ac824102fe36ec15086ad1bb539de0e282490aa200946d58329064a0d7440187b102b209440bf8e5b05421ab473b5589864e0c94086957d8e1a0c4a72fc63107e136fe6d3957d1cbe09246df55878e1256162ac866cab0705ec718557d9b4e55f2ac0cda7048a398aabfc5ad0bb155f612b82451b6d55ee6db842d1ce154562ac951491131fd444455798e16077c18852dd8f6605aa6e7c35d25ba16fa6e5c70f0bb1369eabd95792afa372c6bf825d2a66369a6e5cdcb00ee54aca9981370e661d0423784530a22373c12e8f329b9f10b45a48b4b08f62c7a6e5d52b1b9e54cc6f1841f00ee372c2298dd3071a2c7aaaec5532ab955f66d5817b1b6636ac0bd825d064e0ca4a8e8e56aaf755e46e1825d044e5502abcc327065251c2abbc327065654faabac1d502b155ce246839ea5974b2c2df556f8ac617f4ab7557180a612f494f556b8ac655aaab7c3890b1955b66ca81c31c2155ae1c493c18c061632403c20f2781001e1d88007100e217aab4c5630b19559e403839caacb18dc9a45563820e017aab0c02f00623844a9d8ec6aabf07a40f085af0369557630c8594aab720640cc55598a521762aabc5470aa23b526d5d5031b55555629485d0aaa7156433295518a621742aa7c3270652021c11f554d8bf21632aa5c28b18e555262d692eaaa8f1ae433355458a62199aaa1c329064a5422aa0c32706523b74a8e8e62aa7f00e40da553d805e013aa9dc327065654e62db8045036954de2d187a4aa6b12345435533864e0ca4a8e480b906a202aa98c5ad259d50f6a1e80f2892f125c967552f8e1e043418a552d8aba11141af552b864e0ca4a94c0930c8608faa93c5ad0ba154962a98362aa470c9c1959512aa430c9c1959408aa3f041c187551d8c7208e2a8dc02f00a51e2e3c587acaa33155433555178e1219a2a8ac6370e1219b2a89c039035954463d5877b0f5a4b6c2a381cd0bfe16fc28b858aaa1f1ccc3a086b8aa1b0e142b1933caa1715bc1be4e038c6202041f74de98e661d0435a4dab9b56380c6f455099bda0a82a83c63726ad541609b80c09bdb1ccc3a086b09b5709041248ded017e36aa701c327065208e4a3886391b560974701550386520cac0b853d587b64f5296fc3df25bd5406175887ea9ff0c7c36187a6a9fb0b7c1758c7aa9f70b64055867704520a14133887f0faa1faaa7cc7f5113553de012835527eb4fd40ac44018a560dec20054f58292051c1024401880211ca31ec6410c7953ce33a822905120992a29c6c30dd94e6600c939928a553c62ae83628a1f1dbc1f0850ea9df02cc286872d08e11a5e339847f0d2d53b63978510a843018ca1054eb8e5a1cf43105469896a1b043a8814327ca0bdca3454e987224cf2a73c0e10db612aaa72c7610cbe1ad2a35c75128d5538e3b586b4a9c3019400c54df89aa53763b5850ca9b7032436182b0a68b0c0c9a254d98d0e0a02a6bc307067d535633b80ab04d1534e10493f70e5e49daa68c4c301e9533e3ec87e2a99b1f8442d53e189864f82a65d3190ddd53263b692d2a7c30b949f054c7896a34faa62c5db08e14b5601c814925a92a4e1ea83cf1525530e1e98a7aa77b050c06584b7277a1412a60c1d5039a3dbaa5fc1d5039a3d8a8a8c1cb1f013ec68a881cb1f614bee97d8d42a97b19cca58888710a220f4284811b08c952eea5c8c01096e2922a5cc4b50986290a6b9d343029212bc02080db036614cc00c4d039ae6340c23e8d09096a3452681ca750986340a6b9c48708f635ac25a8d72a96f52dc0ea81cd1ed552de8a481cb1f5d52d62de86eea96702e423953258d824c92a58c6730d3552be1b4922a811b0244046813ea95b135428554ab864e035409f54a98996143aa53c0d5059950be39586d50db249e429e5263a4c650baa52c5f500de0f22a51cf6503864212a2dc0ab28b55286a38925ea783064c16a86c9019e4f0415987e10fd9527e01c949d8b5e06c2978d2f103e9526e0d8803d007201e2a16c305285930f61e78c3ca933) (ReplayFast.packedGroup 6 0x1fe43d99295106255cc72f85170a3639841f883ed24da002422c82611d5a0dfc0b68df090371564373c70b2b1d0e6e27984f725e90dc6441885686db00ac2b4837086ab575c1f141d7a6da1a7a002d5ef1e0e0db42d08f3d1dae075c79b83551e42123420c839d07363d0431683f1001600141cf92c710e90e762d08833106a206c3ff839f000621d21cdc39b1bba3cf476b81d71e6e0d5479084192bde3c1c246836d0a92168401288750ff21ff494a883125b60e7c72f80331cf2388c31c8087047a0ad475d86e703a617021cdcf3d1dae075c79b83551e421064af78f07091a0db42d0802300fe21d43fc8803252a20c43cc9573073e397c1f8809b1b4a00cc73c862b01ca03b47118ebb03b20ad4187823905320944750435589ea13cc1a892f91cf20d541248ddc86ab13d4279835125f239e4add844304963d020ebc3551bba57dc0eb84f509e60d4497c843b2b7e39e21aad5f903af0db42dd87430e6213d427981d71e26187c6758d51073657941b68f3d1dae152465883e9073a1fe47968354873b0db479e8ed70a9257bc78385a1068e4a541ce83b11de64c0c2b087a4873733acaf78f0709e213dc1cd8d531aaa0f546744ceb9e7a33ac76b41d7879a0db479e8ed70b7632c439c873109e213cc26d84dd01ca075c6d28109021a377438980232b9e56f443a8d271e42200c1f587990135075e27984f109ba136c258836d1e7a3b5c2a495ef1e0e16842dd8031003e509c0eb81cf1d76042c1858ddd2b9e34a49dc8cae9aa313dc2798d5109e235743a187311e26187c6af4f3dabee3cf47a0834b09ea13cc97c95f52bc13cf6af38f210a9b10fcade436d9e7a0db42ac95cd0a9a3cb6afd8f2c8a9b3cb465884f509e615346ee95f106a24be41248e78abe313d427b95f31e4115361b6854d081e57bc7838cb1027213d439f84f70892110c79b8f21091a11640128ef306ae0dfc3fc88311cbe39e4728d26d017e09fa1b6c36d1b4a3cf427884f31e8257c479b8e510212138438782591d7539467288f40abf7576c1c18ef2aab3147caac55f19e7a57c4258854d06a63d041258e792bba11322a6c4f509e61534af2cf2106a24be4add95bd1cf23774adfc24d1e8115361b68da51e7a13c4279854d1e8256fc79b84dd2b5e042475d825b1bb956fe2a68f412bde3c1c658848d083657f26afc3d31abd153679e95ef1e0e32c427884f30a9a3cdc2468f2d0822357423d8cf08a9b13c427995be86db3cf4af78f0709e61534af28f372bf63b5c1b695bd1e424ab624687938832349a1b6d5fb1dae007caf78f072bca3cdc0188347196213d4279840f2bce3c841a892f9088639e46ee807d01d6026c3c992ad0eee1ffc1ab95db06da3bcaafdccb109ea13dcafd843f1e4257cc79655fb8ab20d7aaf2c70909e213cc26d8cb10876579479055e38e1213c4279844909b5153679e854d1e6e578cafd95bb2bed57fe2ad93a4abfb13c42798d5d0e621cfc79686b108fa3582afdd5e32bf310f4afbd5e71e4157ce22c83791de5578e7a095f32bee0d44af155f7abe6574c22955f3809213c409984f309ba56bc08755f1aba63b5a2a6cf411e7a57cc711854d1ca309746ee454dabf23944af78f0709623d0401884f32bee3b5c2a6843106ba200c3c8805301de3aec0ed95f11e4212342268beaabf3006c00f8ddd1dae57deaf78f07196257d4790848d0e6213c439f84f31e5a1ac469d84f308fa34fa552c4f109e62a8423e8aa4abeb1104add55f39e8257bc783801d2be23c842469594abe313d4279835125f2092c73c55efabce3c8427a84f309ee0e9c1d2800f0a621032a13c6df1e7a0394a1355ed89e613dc02285b7075957ae38684deabd318e411e55e79962579679684592bb63bcaaf1c4f509e64be421e95e19cf209346ee55df90da1952aeec4f509e656e2aedc4f509ee0de2aecd3f506b939460e58e50aa8f18e4aa355d18272111c060541b80c6506aae5c4f509e634c425a8d3899d733acae78ddc99d756ecae58f2c996333ac3a187310c4e13cc27a8d3109e234cc3988133079a57442dd95d90b9a34e425a8f3709b61384050805d021e535c1688cb1028a4c92aecc4f517a601dc72881cb1b494bc603185e325e1575eae98620abab5744ae9c55b06c557463a187310c4157361b18ed6ab97104c7904ceb89e213d469995cd09ea13dc67584f109ee572aae7c43708423d04ade8f20ab9b13d469a55cb87c63c4aae4c30d0e2d571e9d98336a99b1b24a669472ab83046c2844ceb87a60f5467555ad8eba0cc29d9d3b30fe156ae0a2875f0d8212d41759501280350043754d879b4a3684ae08d870d2a02fc6c74d879b425704ae38d871b4a56ac2a295acab8f103c20995bb1b39361e6c38da4ab8b022420655adab5a218c4008354ab833604ae0825d1b5157066c08da51b4210b4ae0868d004656ac2a2835b0ff61dec6c395acab8717e42e955c19b0257046c993230c7209246c555c184ae3602adfc70909b556ee27a84f32b7556f631b9352ab77022420355b986a24be26c3c1891b0d56de387810b09bd56d66cc837f1b0556ce27984f72b6316b41d255af89e213cc38784daab5713d427b83852b5556b627a84f72a1a56ae1bc8d98ab532f5c25a8bd48ddf1d443774dcf8b4215246e754c3944e4c445174a93853e4b4a532c4b1096a)))) (q (q (ReplayFast.packedGroup 6 0xd1c2468ecf2b761f041cc862b0a3a1dec22ec17f0b1d0ed676f8ed10d1e35ec27a84f706fe3b141c583b389e213d427384f309ee33b46868d091a020ed41d984ff09fa124c248845f08ba4bf21f6c73f00121cc435883e9000a21b41f686910d1e02fc74d43ed803e1514419835d0ff61dec28c83ec952b13d427b8dfb06fe3baa436c00510da15942b186e490db001479a801f0a8a20cc1ae87fb0ef61cfc39886b107da1a5405f8ea6906710c42128f348a33007c2a284f109e614642b285630dca20cc218844d06ba35846b187ff096a577a419c4f509e613dc1a892f910660dfc1258e669067092c6f546e589ea13dc702837f1df50fb600f8545068613cc1f68f0b1e6a10941ae87f9252a1b9441995bb0f4a34fc1ccc4f109ee0e646ab84b701422a52419c4f3089a3c942468d608f8313d427995c48dcb13d4279851b0c5655ccae28f2487db007c2a287390e6213c4279843106ba1fe43ff886d07da11346b08d63096a12dc32a8d67153218ac317862d0e2a0c145508e6e87db10c42a2834309ea13cc1a892f90112103431585310a46195436f86e10dca092c3d28e7d1cd2398473985a70722382c2c481db2b850fa600484f509e63cec1f48f1f06a24be41258e7487d300241f492e7000a3cec398873f2bea3c7c3588f290d1e2a5c1f5c4f51a6d0fa6add8f1f1e760014398873f0d623ca420a868f1a590dbe27a84f70aca158c6fe837f1ddd0026002800907da4a0c55387c11da6007c00285452b7a3c7c018834709ea13cc27b8a9b1a4a349c68b835d07d20fac1cc87f90eee1e941b78832953756f478f84131e511f065538739196215146758a9b0f81020627884f30976020254dd5bd084a3c6a3e0d5bd00922a6c3e08f2299d71064ac84cb1ab7a012439c84f1026613cc767848d2b2234ec25f84c11a822a1c08a870b061a3b6c0ea8bd4980316bc2e94aa7ab7a012477f8f051d9210645538f090f8313c409984f31a4e34a425a84b71a5e1f045414aa7ab7a3bfc7828ec908321ce439884f109e616ec0ea8d271a522f4425a84b71a5e57245414a9788b2290eaed8eee8f831c2c08a43edab7a012409984f31bb237240888dd1091a0fb454b84111ba90fb66e48dd92b7a374424687392b2213c42798081898234ea004c049000a04cc20780091bb237240888031010237843e08a43087e37142a2801f06ba1fe440187910f62014c0778dc107da076c532cdb1108a36d2521cdd9009204cc08884f31ba212345218a651b8203bc5434a65803a076caca8db0948713c42798a4317fa03bca5c8dc10e16300241ac1891b691f0600487c0903b36c40de8db48f83072c6da43f1891a397a1f6c70b10624a54207831707da374424695731cbe169c6dc82b51b610fb63858559081e1ce427a813309e60d4497c843f0c6e0b3c6e28dd5264605242d78545003e0d741c8868d0a7a174c3fd85610bf21dec2c440818062103c00285410b4202046e8843f1b8a007c1ae87f910061ff494a879125b62992040c5a1000a55cc94a886703aa16842a092e91b6900262078049000a04f4099844b0886002402383ed01020fc40e385a30f822a941519335264e1efc7678ec91da6207cab947c18b461504221844b081e1f0440e8eff1d9239a4318801f06ba1fe44188cea903b2a6c767848d2ae6207441a8e5f1cc92a6e00f835d0ff2200c3fe92950f224b6c54d47c1838e3c14769801f1b9e17fc7264081800a103c225844300120fb43e08f291e3e3c1476983490b4e151400f835d0ff220644188cb1154a39d4040863107de1e9422c88338ac24c0c77747c1800a103c225844300120fb40248133027a011c39c87310e7e1f0477f8f031d92151400f835d0ff2200c41887b1154e146c6758e690c722a9416693230d724b04141817f106533ae2218eff1e06103c04083ef08b23b8c981834d0a5e5232553c83110320d246588aa51cd2020431883ef0f4a11642b093031dc51f062d38aa71d9e1234ab98821103a1f0441a8e5f1cca2a94658c2a303864cd2553c5a70a8a007c1ae87f910064a543d89573108a3912552c6391543021c11e43ed8e7213d409984f71c26385c70c8e1d1c3e151400f848d07220d743fc88030ff61ff494a88310f221dec96d95731cbe2a6c28b851b1c1638941f68639010e08f422c82cd1c2a4c8c1bf868d1bce05fc99e40098886112c207873109e213d439f84f300120fc45508ed11d9e3b24769848d0b4234c469d957308fa207469f88350d720a7472f926d1cc92a865508f0506864cb44018791003e0754abd4aa186864cb43fe92db10061e443fc9295003e00142a08a9b1e060e440ea94f70312390254dc0310b4229961cf81d5006255c21f8c0050e6213c427a873f09e63c2479c8f311e463b6c2468545003e34c469d835d08fa1fe469f88310d720a7472f926d1cf900262ac80050dce103c22584430012012439c873109e213d409984f3022a0fc47688ecf1d923b4c755848d01de2a6c5508aa50cbe2a9c19f82eb14c90fc600e854707e20d7242bc3911e510fc600e85470ff2200c41887910f6205640c5817f10ea00c402983f11d6e3ac4246885690eb3abc122883290af397cabd88339bee3a3c734881b84d649b21f8c0ef02db02fc74e4009803a151c27a84f703a2206c7558eb71d6a3ac4757848d06ba) (q (ReplayFast.packedGroup 6 0x37ba6d8c5630aca15fc004834714ca09041278e671b623ab2711d2f71be9384e32f83189bdf399c1bf8dea9bcf13d427b8df906fe3b9a6aac4f509ee3a341bf8dee94cb13d427b95b490eb02fc1a344938a62148c2ec445f807206c21b7c7310e7e124a1aac347000a1cc439f835508be578c1b78e9d0482093c73a8eb70c72124e35c932286df4a0caf18ed3004a1f0478f85470ab23ca4209835b0ff2200c3d987b106de1c2c72688452b1e387a1b7d5e306de1ce40998eb7048a39d4552926d059a098413585af03ba00e40d88e131bf9117e1a380091aaa368a1aac0050a8e0d1c00484f306aa124ca988e2314ca117c764802508320d6c3fc88030ff61ecc3d8877b1c4a394443a8eaf02fe09140ac8e69036e07049368e1704c216bc01c8de70361394627995310ab21c2c72088452b1e385a712c45f0a8e062c120824f0b1e39a4757868d28b9388e3e087310e7e02fc35c8e970482093c737945d1d61384e0bf8de783d605a26d8c0871b0f041c0514a65891a13cc66f483582721cfc7284833906609041278e6090673a141228e5c8f83110cadd44939b0e365a1aad283068f00240028d81092637841aa83470a8e0d543e08dc5004a0d643fd877b10061ec42ac883514c91f062ac836286ab0d54ae98dc4868f37946f384f3001236042498de12a6237241a380050a8e1f047098dc5004a36c429085231c460d6c3fc88330f49388e207841f26a637426d8c0251bca379c2a3835909e654c46e483470a8e1f043fc87fb0f4a1dec2d388351b61384e24995d31bc138062a38189278120d62a387c10b5e077441a954d0ba920ce2d38db103ba00e40d9824b04b2388c6dc44938012360427984f71c4a00142498e01000a151c0048d811066373603b8dcc906739543e08de51bce0d1c28e877b0bfa20cc2c44e01800a124c00285471c2615747008dc49cf313cc27b803b075939562d085a31b9257b46d8449389263752709c0051c260d8c6e24e25a5ea3722711c2b51b81384e2a38e01804a0d6440187b1106a05646dac1cd1b69379e27a84f30c5a18bc6e895b91b7137763a1873109e213dc31083e29af70e2c1c28ed09acf16843d24d559b0e57fc6cb4d538a8254da6a8c10706312a9e11d82ce953310ecade486d821613823d6c39129d2512c1ac479babb63baa2c5c4f509ee15942b18d5086ab576c1c28dc680130024ad983548a330f8c6e643558e861cc4310879a8013001427884f300120d542a3801d10da2a640e58da50f5e1e3c55385191e12137401880e500a514660028547003a072c6d287ab0ef606242ff87ad08be354c78585190b152a9e3d7880118ea103c22384491af63b243d68eda953300241aa886d003a00142a38e411caa075454c87ad8b4200c463a87ad081e111c2248d54953355d40c58ddc90db21b45538d671c6a096472c8245153238aa6b3c4f109e656da553c0051b4a1ebc400886d2bfe00742a38c752bc656bc5538edf04b23aaa436d5ff003a00142a38c75081e11246b385f91bce06246d287af0f5620043bd886d1af60ed476f868f0b15359eaff801d0a8e31d46b38d7b10061ec46d28de79cb2094c6eec0bf1c5d369600e8547039606240ac4d7b86b60e444364d67803a151c27884f71c720ed476f8ed10396062434781590f561dec2c7839307c63b2a3cdc4f109ee0f8c3cd4d618e1e13826afc3b106d93576a25835a9aaf51441ae4d55868e1ea43d7880106ba3b3c76f83b50c5a1e923d6c4f109e61ebc3d6878f25b6014c2e080e50dbe137a6a9cc751dfe1ebc4008d532a5a3b226a9c349265a104c7814d519dee0dfc7004d19821613c427984492bd533b633a87a6800f0e240034ceb8b5e06ca658c391071e3c3a63ac43d2b752a9e5538004953318e454c4aa790da0e441ac4a998892561a436ced11e6a3c6c20f835c884f513c1ac4355801237241aa84268f37012409e807886ab0d546e2801f000a15141c2835910061e4401884f109e621b43cd84dc90db37541aa8dc5000a0e1401884f510da1a3c6f2843b1ba22a5e22c8cdc90db371400f80050a8a0d643fd877b10061e443e094e90b12013c10d8db486ab21b43a1873109e213dc1aa486d9b9a0ec427884f509ee346468e8dd508b2374423a84391a2d20ce3478dd48f37039402643998e1a19b2004c049026600241cc8dd902221e6a3e0c4f509ee15942b18dad06fe371a3cdcde5000a1cc4278873f1baa1ac434787c10c572a3425b8d4489270e2c213d5db1b8d0fa653e84b71a190e6600483e90732124c31595f50e621cfc27986b10f3620cc213848d08223582213cf25084e34b2419c4f10f82351405084b715191f062798d3e8f3713cc78d848d1a7d18ae0048005017e13f228dc4f509e611f469844fd89fa1a443478e9a89fb3cd434a8ea68927001478584fd092614663478f0289fb1cc439f86b089273c2cafa8eff0836001478184910716576c771449189e213cc6848d0d19ee12dc0508a7c88bf13d427b85650ac637dc1bf8ee2876f1e6c1db43ed8a36145cacb43b589ea13dc2b285631be60dfc762439987d20024002873109ea1cfc27b86b107da3b2476f8ed1084e1a3c1da8df308be12341cc8ecf07161f04762852b06ed117e6f9813909ea1cfc2798d61141a113497c8e65050202fc63a82631d110e662b2868f0a86) (ReplayFast.packedGroup 6 0x41c2798c12f00f13cb67968f31131a0b5c46b4f3185b20bc445d4f2d92f2269417288be9e4307240dc90b09e273c4c107821311b53c4e475820d12413c1e0a5814906223bce18c80d5059d3bae017928e9dcb4fdc0d64ed78216028a765c08301453b26344946c9d7715ac2b68748913b120c44e4e6d899e39b2750c67504cd3a4e265940a9cf300e401a92889cdb0fcc06b84aa9ccf1cf439b864526e5395629685250b29100605b84009ca315cc1bd4e3d84ae09147ef4e2b9c560e141c092409c5748c41c792249c4b3894124825d2301389680b824b1fb5388e711824b0492403a711cfd904ba45f270ece1d232209747f04e1d849609248164e159b5605fc0be8e9e9c0b04cc098863d0479380627b8069027d37ce0968df29bf712dc28247ad88fa1eb26fcc22904bd37de184930a9beb17b429e4df38222015c93e48938ebe224a24ec043093a0eaa6f8c039036537be3b086b09bd7205c00c8ddd89e651626d8c76d15252a5e20b842f085a3b7cade8ece950b050c07947c1828250523d6c7572961146e42a87f525090fb61d88d1e87d713d427984b71a610ed627a8a8486ab53c42bf851b068e1f041da8d7b06aa0fac2bf8347076a02fc39f857f0e621ae42a28d7b0f5a3cc474d802503162a5c78783ed260d2a5e2bf8ddc8f5b15fc6ee87430e6213c427a857f0c3e1eb434a8d011a1a525422c8f0c8f5b1d0c398857f0c3e13d474b8ea31d2611642fe8cfe8a370fac1da8d7b0a361eb4aee8a650a8a008c1ad87fb0ef61ffc41f809707660ed454b81391b611eb61da851b0f5a0fac5328d7b0a8a008c1ad87fb0ef60dbc1248e6d1c0238aa28dc51b1bcf0924739451b87660fac53283b51af61514011835b0ff61dec3fc881909e613dc31c825104ae3a6c75a851b04d64bdc3468171047608e4294950d03d6003c15a83ad029a38744298f028f5b0fac53283b51af61514011835b0ff61dec3ff883f012e0ecc09c82490f5a577454b8db18d1a146c0604a97aa1a4cdc54b47ad9c561eb403b8d8a9b072d2423e8b4a9af313d42798d558c6e10321f5c3eb1da20ed42bf83470f823b3c22c8ed10e6213d439f857f017e1ae4744869503162d625a9c6390ccd2a5e0c48e44906b1d5c9de44918492095c73043ed8ff61decab743b39bf60ed42bf838b07da37cc1d984f5068e57d454b8df887db0ed41c5836f0e621cfc2bf8545004a35541a383ed1bf256ec63a8443081e37f43588b5309210fb61a2845908260d6c3fc880510620fb43d2862d0c62381441a8dea9aab0ed41c584f519ba0ed427a84f308b237e41a892f9049237aa54ec4bd153929de22c8d2487670ed41c58a65012e1cc427884f502661cfc279857f1aaa37f41d98df70736360c08880eb14e629d453c8a7708fa12d41f48a7f0cbe1ac26aac3b507161cc427a873f0afe54b43588b5319ee340421c84591bf10ece1da838b1af2025c27a81331bfa0ecc702855d1aaa569c6c181111bf203ac22c8a7487670e2c398873f0afe191c34786b1076535561cd8df709ea13cca96855d1bfa569c7118df896a738143478dfa8a371cc413592f7054214ac11c833f04d637ba1f5c747027a097412b825104920fac7028ec11d4e3a0421fc26b25ee14ac6d843eb8492094412b8de707d637cc7558e891cca18e46aa43eb812e04e4060855d06be0ed41c5824904ae13d427984f7087e111428d863907d637c475b8eb104d64bdc22c823b0a52003c1d68e351d5e06242468b529aab1d0c09e8d548a37025c27a81331cea39bc22c851b1cd20e6c0888d8b01d629d228dc4f509e638521f5c445087e0ed427884f509e637d4135829d1bf237f422c8e25073637dc24683eb0a3635a2712cdfd012e13d409981111b0603ac5424df58c7213cc27b823b001e0e9c222843f076a0e2c27a84f31bea37e46fe8df71c47116470ac48d19f537d631c82391bdf0ad43a3813d02ed379e124825104ae1d0c09e8e9b1bf63ad473986391aab09ac0b88239056a4a22532ca651aaa379c76f842f1da1379e21b842d1e6935566aa8a65081e56f4767842d1e3535565328421082e3b42532c40f06c1203640687ae9037021c05147ad804a151c2bf80091b4a10b4a1d43b5abb6206c7568d551dca1eb41da851f0afe01dc5328e3d0012072c00d8da50f5e1e3c6ee870b2b1e54f470a481babb6206a6aad5db1bce3ab440dc57f1bea1eb440d8257068d206e122824f1bde206c6aa4de7abb638f43018731079a15fc3a186270f5a0ed429484f30312388c004834714ca1f0468c8e791bce3bbc771848d16bd388eaed8df5076a14ac3a3813d049209446f78d5504d636c611c82b502ed2a5612b8df08f5b576c372825d1bea0ed4295857f068e092c1298def1aaa09ac33743b5876a37bc7118d55260637d41b7857f0a8e062c7128253068e1b946d88ec5004a2a5434a87ac9b631cc439f855d08961ae4a48458b88420d721dad3031bea04e439f8227076a09f497243b584920ed22b0cb65079e2d0a1dac57f10e90dbe2bf85610aca158c9818e51068e0dbc6f78241017e35521b7c57f0ac215942b193031ca20d1c2898e231aaa094c0c58db1049e1b94207844b1d5a18e45528a95076a0dbc15a83910b1638540e294f69c474c0c7114e518aca158c2b08df51c4b09241288def25ee35526f7c4f509ee))) (q (ReplayFast.packedGroup 6 0x1cf4584837b2c2a2c44b00860587a21d542c0847f0c0a1fa49d550bd8aa615642dd872f0e7a1ac45d7883707a22acc2c2851f06f61774a4f87550c0a21c440896152b2a2ecc23f8394a17306e485e8385217148167159204ac0b04b414056018d62504aaffc4ad094e036c9a453b78ebe4edc3fb55f78eb61422adac75b0a0150562c09414824f049c1dc54e986d2388a5dbd601184253a45db8213170503e629380f8ab43564409f547f890e512e1e795a2a82b121c96e4cbd87a232f29e0c2c1027d4ef61ee8510a5bb1d6ca0a8508a523023c09f50d59e6e180483f81ed21a9430607080d9081542ee05c827e9f434b743d447e98fd221da7bbd0d521760e148604f4d804a51fa3dbc86710d620643d8929102b105ae2b495a081f303e4a2595b52c36072c0e69271277a3d340bd95ff27823e8401585690e5e0cfc16883cd065a148428f816b03d617dc0d783dd05fe0bf415a8b6516da28c47bb8143049258120b5c7b702d556d6b0d872f067e4b4cb0f859d1f6256d4afb561f8e5e2a4ab0dd61b17b158763ea8268ac37586c10a961d0bea2de2b0ec72f067e4b4c290851f2b6a17dab0dd5ff158201d4397833f25a6148c290851f156a58442fb83dd157e0a7c561859d0b02121c14c80bf2ade580e8118249230d573e04795cea89703e4a2581cd24e2072c9de8f4d02f62cdc0bd9602ac330504178887eac2f0f8c03c484390861fb2b0ac73d2861584e046840aac033084a748ac0a8ff4fd47a05031803a40c4a9e5467803a000c818c78b02b103e607c81cd0372519ca3f817b2c22148428f845f02ea40c2a3fcb3728ce03e41089611159d515e065945728fd519e07c814d01f22cdc10e821b16152e9603b91e281f3148428f944b01f2570cb0885f681f31cbca25833f25a6148428f87450e862e9407c85f700d2565cb004ba5ac262adca25872f25a6300c19f81870a46148428f87450e6e1d0c6058751174a4c642fb845f00d20c5cacb82cf027e09b4ab75319ac22512a5d2c72f067e1494290851f0e8a177493b805702022e9498c86c30bee380493f85db28ce2e5207cc5210e5e0cfc17f8df101f24b4ab09cab7042a512c5bc96118e5e0cfcada92d2ac1f006493e9432abaf575c25653198e5e4b4c033931929a5583603b8510ac170f9c924544ba8962f6207cc51f284e565c98c40f781ee046407c5437a4fa50daa53c647294d5826a3294f2a70702649c15607853208e298cc7370e861cbc39e95af04014276114909ca5fb130c918931925f95816261923125de03e23cec7510f395736ae68174ac0708745855413a826086410d8cd4ac0302f409f47b78f6e088aaffc5210a3e530698794c100f157f62639484abf74adc14055f981a6037418b55f78422086caf7858115b5579eaf3821d04223052afac5bd19cd3086610821d0422086c56555f3abde57c6593820d185d57be108821b159957aeaf5821d04362c22af5cb270432329aaf3cc2f041e329aaf2c0e1059d30866108b15041e2b6265fccbf079e333a2b0c561164d1f463e887d6aa2b01aca8a55e18666222434f55dfa8ea1422ac8c12f2b22080aaebc0e101ae0c5aae7c2b70479308610c820d184148f691d85ff247957362fa8e50ab931cbc39e86b8a8cf519c5fb55b78e9a193434d55b580ce56d4adb55c58c5204faab8d571172e0a145dc55c387ba4c02adfc29f0b394a06940816aab6f1d143a19427017a564409f55b58e6e1d0c397829925bd56ce0f68aacab5f09c497255a7817a11c2ad1c1452969565e01b810100bd20de5d5821f1569203e2338837101d5656ab9821f175e2eac1b48bb2aae72ae4ab98ab4a7ff4ffc28443738ff220141b9542f8eaa50baac8c2bb00824fdaabac2bb036555ce1b48abca94f1cdc39794a6aae30a241498b8aaadf1d143a1823b04720adc045813eaa9b0514a2c553782865162a8ac039040554461b48466aa0f0bfc11e54e9a9d2085c10f8aaca9d32acc10a8b74a9b719d434d54a78c9e19345f794a7181553460a284872969530603485f6a97b4e4c95587f6a96b1d7ca0b87f6a94f134c388549f9772087c56154958d924c22a47cbf30c9a2fc2a36c08d08195176397873d0d61516624381d783ae1422a28c78f2af5495e1c1925680ab19d434f40518cea2e62001c05500060142a27c219166d512e5d6821f156d50ee9b68508a85f19d4302869f110621c2a13c0670405505642788730c09504e5b5821d162d4fee0fe85f697372e6c17582d317512e6e5cd82df17754f9616694a701ba017a9f1d5a306b14f061df92c2a77b147c0fe8174a75301040d85399842a2f229a9d4f527314cf6276948ea66b11f4a5e532d8e6e50ba92bc54924ad36266d38d888b17008c2c5489d8e9a2272993c1892a214c9625a93249f6353047d852fd8e9e52d297cc14329a14ba63ae93e2a5cf13149fd483988fa20e23cec2df0f394b7ea8188a49c0b023c7024dfb828637ea96dc01d2ae91aee19386ba830b15940c252c7803e0d7294fc549253d4b0625d93a89e8315447a04eeb838e3baa947c43b2a294a0e3b892d2952f103c54b527b85ca536a920c141282548c60a193e4a44b1d94448519186864cb23fbc75f0fed40b60ee949ea01f110ca834fdb80d24b7a6ffc4f324f50ece1d98dfe9e8300941ac4f3d828e052479bd0c703da) (q (ReplayFast.packedGroup 6 0x2c32111c20f161507e60548b0a815b2eb4054c0a90e5e221c07c85eb174e02b410685eb27ae30d2056d2d30a460a6419f82ff047214840d785c9159e02b41118af8815b0a6458340a98e5e4b4c2918299067e221c17f823901f217ac29081af0b922e9c6d880a9178a2b6c5788223160902a65d380a9041a1d5c39792d30a460a6419f888705fe08e407c85eb0a4206bc98685c905a217a429f85dd0f92121c056822315f603e439792d305322e9c44385c9067e0bfc2f58521035e148c11c80a90f920f3c2ee853f0bd20b449868757041a121c0568675050628940a194590afe58a431140ad864613a45118adf15ce23940a181930192018c1e7850910921f0c3ef88230f0a07e415982ad27e600a436386c504560dac1b480ad0a391f261068ae315ee088e0e6909c81532e9c07c85eb0bd21cbc96982830532221c986833f05fe05343ab832d0bf22b445648ac7144208a433a814304461f2456687b3090e0f3ca2c8509109a1f64a79826701524a4a443caf301f2221c9eb8b34a097225444b888310521a6c34c838b27e52c1e9eb8aec910f2e9c6d880f90bd6221c5838bc5841a30e2583cdb11672221e4438af3829a2e9a443cba701f21cbc96982830532221c2f585230a4217748259277035e08e45e2964315e62c1c24381930452426a5e2c64d15ca19d43ab84e9178a2c6c44084870d35412e07c872f25a60a0c19f82d10bd22cec32687572c662c6c515848709861c8c91848878eae13a42f485eb0e5e17745688acd158e2b7424383cf0cea193434d888711022144a7f9231144249dc5644bc5ac8a53fc57c4ba781f22e9c9eb8bd69753193ca474ba781f21cbc9698299067e0b441418db10bd21cdc2ee8ba71752172417f86630e2212c42668bdb0eae13e490c84e9178a121c280884d11062adc2c38055171d2f165c68b9d293e2f125d4cdb117522f6a6f9c0b306f611c25d4c0f90bd61cbc9698283067e0b442f484f924322de45d3851f053205e429385250a46148439e934124ee028411c8df32c862b145cc8ba90b0e0574114904f0c2a412a6f9c75709f2486427482d10bba19346f9937f171a41f45ce4df38e8a1cdc25895a92bae37cc40b83a8a6834fe4b218ac50b0e4d029fcc7570c9a54dc9fc937f14794fe63268757246251a4391848708fa2f149fc8bc2aa6f130c51f537f890e593a9a0c7572c862e64b008a48a09b08a4826507d8cea1b0ca7f888f26812e9e27c872f067e0b449698299050636c407c85e90bd6593483e930d05fe4864a9b96512ca62f2c5f28ba726fe291ab29c7570906140442688830c9e1a8434d8675171a161c5575651898228faa9bcbc115762e445f88a410b0e19d43ab9536a0fb13e428f81790a4619a490c8bd12ca2594c6068ac3172e194c0ae965520fa49dc2725655972e08e45d3822920a1594e3ab84830a02014642688830c9e1a6c3918050aca312fc5ee564f8a021c8e426884b110621f434d872326815936274872f0bba2df45c28b710906193c3ab83210cea1a6c443888110a21e9c9b58a3724ee4c345b986c3170d4dfe04c80c9079e12040a184c126fd431e01e81b0a173084ca5e8abe9a2b42e40dc90c697772eec68a820f041a2c6268acc2504322b725ddcb87158a084c5dd4cf99a2a193c67c564b8c9e3532b24cce7079e348ab23d0d108be52da900d23b24020e149105645967608345ee5643979a083459550c9839a4322b20cb7b079e2e02b1fc063105702ac415563d8d82032c37587a18f4203cab1dcc1b04322b4a864c1b9219158beb1d820d2c5d58ee60f821915ad58e660b963784322b3ab1ac5590d6158ce58d9631879e2cb2b17c20f162520ae1b48677105558b6b168219041a308ab16cadb041e2c5ab15d62b0432083460a562b959a083c584562981f2184c03b94b6a1a306e40e690d0ac4f2ca41068c30ac4b0baca5e562395862ee41098b84ac432e041098bb4ab2b587c55a5219977a56545eb4e2b9c5648641c491fcac3f2eac1098b76a0e3062483850bd8d8642f2b0dcab72c2b084c5bc5601828619d4a2c5595879e2f3aab7cab9079e2ad2838c17b20e14f3e26893cea13b064c84e54cb856a06baa4fc6752999513e5f88ba7098203249bfd37f0a054eae05c82808fd31d5c326944e81f31fa49d580f92c225196a4f8b3681f31fa439792d305320cfc6d893ab01f2154c2ac85230a42147c6048ac1172a51942fb8b8302f201a40ae956f1792161c840824b209d5196b0887e8a5fb0bcc97e544f898648c417b94caa7571fa49d587e901f216ec39785dd25a60a0ca32821b042236c414c9611289e2b1c56b8adb07aa5652a32c72f0fd24b4c14180f90b7617746d882992c22513ca329601042a2e145c0959516e1580655f8ac3155e5656243942eaa2b54549fb52fd8c9a4bf29d5d311275603e2a66c32129994e069c0850698972dac1068c4aa5df4bbc2824f51839606e47a8549f841a30daa17c581285d51961ea8bd6a89f57bc55a821516ed50561ea9414a757175c3879484a17b0c8433b946529a91fa63f490bd289e1fa45ec50bd8fd232da415c82b077120de26182f129791fa607c85530ab21cbc39e86b10fd208745db85f5043e2ae441b851f06f603e42dd85dd293e1814b0a8abc8fd32edc2fa80f9217a086c58685530ab216ec28f872f0bba) (ReplayFast.packedGroup 6 0x19645bf86b50d6211ec14e861511ba05e45c242ad974e01446d896510bd2179c9eb80ad0a7e56542ee873d09020ab448b86c51be61c8a362c5dd0e7a2acc5568ab90d8a05143af87d0922f179c39e80b102ea09fa156c0a900a22e9cb2885e7053a05e46d885e50d3656542f485dd0a7e12041568a3b0e472dfc48b8723042605143af867716f61424a20937e94772bec30a8b84855b2e9c0288db12ca202a42f285e70d36565424085e90a7e13e414e82830bba2acc5578a3b028a2dfc156861515f5249e49389250a7923762f385e90bba1cf446d88dd156a2abc51d923115792e160bd906e855b13e455982ad2c4a52d45dd82d3293650b45584ae782ba5352491c70b0cd91a6e34d892294930f3c1b487d194921422232c56b0b3101465d384652c461194028873d015224fcaeb8c0912824dcc3508bf90bd22f942f38ba7170a1cbc2ee92d305060a645618b9702f2057433b80ab29aa1f6c41e88291796166c1bb83692a224fcc1c9906c88cb2e9c3e8846527ae2eda48bcbaf17560f3c48b4a49a8ea4fca232ca490bce17a42f287d100a22e9c054873d015a166c57395950a7e2ea41bb846502ea1c7c55995730d362e249104ba98bce17940288ba701521cf4350909d0d3624849b9453f8a7e55ba232cba716fe179c2f485e50152177448b869b08ca1c8a5c4c2930bca1cdc1e686132b460b449d48b9b2c66590a5bfcbb3157a084c5bf4a498fa22e9c5db482b80c60f3c41547d180a21cbc969833f05060a6416887d11122143428884b1098e4f5c1e695d7174e02a42ee8b83172a302cb148bff07ba19d4a53874d0d822f245f1904b0dd51f4602880a90e7a1f442f285e714922b9e5c4848715ce1a8449d4b89978e249c492847d0a7a1a845e14a498fa2179c2f485e50e5e02a4969829900a22e9c2ee873d0b361f2455788db11ba2ad451d853d0d422af251dcabf155a2ae4ab7963e8fa3575c60187d1090e2f223e8d5d70e5e2b0496982990152527c3e440518fa20144aeb93d718111f4602893d70fa124660a082e90665245e5ba8baf176658fc5c5489d9c5648123e8c0512bae2e9c5f78bb72bae02a41a08299293e2b045e484850f911c8e5b88213155d1a6e34d853d1e26245a34dc91904262372028c051174e586c5d642ad943e2acc55684c105d242e2028d6510bce17a42f28ba70e5e4b4c14c817900a230145f88be5055a12045e542ad970a2b0c9698299172e05745f8833f055a291c9869277181a19a40d7865321a50ab65f882d10286026415682ff289e0f3c5e542ad97e23034334865320f1014639792d3053259442f48ba70bba0ab4028930d24ee1a6c2418b8117c22afc5c98c0717460c8c277867502ba1d34391469b80a2594439792d3174e179493b81af261a19a45d485e7053205e48694051aca20ab439792d3174e179c14c8179067e01442418485178d014614c828300a2291451b8a1f14721d5c0ae86750c9e1a6c44087d529e609a451d811b05fe2274524405185a20a64141864f0132014417f8b8917022afc5c98ba302ba37e43e894f29713193c3ab936b27062134064888329b62e22028c64f050619a40288b81157e2e4c0ae907880a31d5c9b584c100a10ab639792d305322e9c2ee8bed16fa2aec5c884e90eae0c8c0ae8675055a4c3493b8bf317421c8e3619608855b2e9c5be872f25a60a645c88abb02ba17a45ef80630152179c2f28bc505060cfc52082ad090e2f02156c143172219d45d38b7d06461d5c27482d10e6e177439e872317e60bfc5d080c9299a08a4a7982ad267a2fac3ea850517d2220425883fd0d3651ec98c5651abae2f62b12c4bf2c49593e29585310bed03e607c8abaa46348c49b9564d86a20d3473b8934ac8b0ff46ff564385d20b4c51d427b82ea09ea9d4c23105924ea416540f981f22ec2b20c0dd036156ce09a8078a1a7434c83c817b2b6558ee1fa846e855b08a442688490fb21f7ca7981ed0559575e5d395d6ac671cdc39784d90cb61c42b14c5a90ba5587e0a3814b04f558062d9845ea6db4db434e472385ee1c8aaebcab7042a2de2391c4c30c9a1c8c28255a9a9fe1b0c1729537911e1baaa2ad27b05ca0324a2a549f8ad6165280ec5a90ba937d62f88df488cb05143af828d08fa1424232884ca00f40742099006a91f004c02f5469a04a17fc81153f995be2f0c5e5847917814dfe0559510a683489418c44659106119432394b0a633191c3225293a13a14f2491c921124614f2918c3f508d70dec235509d86a20d34235509b81720a04958907d82960d44321853ca09f24fc4a0853c927724e449d853c978b24bc498853c974f17ac98c4b078be617d439e8df295f71cbc39e80b30d6218dc2374af3851a0152232c67701561cdc39e883b0fb21192578cae7180a11ec5fc4ae7890e11fc5fa4adf95be11fc23b8bf095bf2fa42428bf891cb16042c38ac0910f05240a394268f931cdc3a1872f25be1c7e0c4871e88cb1194a2d83e5044e191238fc17b20ed1a861fa932a8d3b1a8438f869c8f0b1c34334451d815217520fcd63b041a083c58740f984262df2056d621157d02a605480f90bd602b428e80f90bd602b40fc820f015258e2056c0f90bd6586c05646c798320f3c60a46c586ce50c4ab9453f89f2587cb2083cf04262eba28ec219041a305a1b5d62b079e))))) (q (q (q (ReplayFast.packedGroup 6 0x32746534cbd997e0f5465e43378eba0cdaad0c5511e99566e1e98cd88c171d743055595a28a445489592ad227955ce1c4838f222155bea0b9284aa9b43d48a38691229532761e98c9ca55705143af850925565262a88c75d0c0d40c60e19030a9e74decb20934ca9b7067402c81e4a99b024c22947a180920782376c7a10dd95316a4584e0a097036c82542218ad20882a5ac64b1139529e2ac8b52a93f1f4c6fc52938d424a4a476c47d0ce623b2a1dc75708fa50ec3d65495847614dc93e542f825a04d4023927ca2cf50bc750489b8e8a1d0c2d981b522ce00f409f47e7863e19d4144822911361f743f3947d9d42048609082b0a8f7133438854758c96120c25f946a91132224adb546982920782a27c6c30e9a19d4a20c22910b61f8493d542fab361f5a536c2dd05be29b23ccc79910c9405e12b9016a82b16a42e85413852624629ffcfe50492455a9d4c1450a114dfe2e7853ca31b463400c41d78eae19cc23e81d6a67b19d4146906ea6331d64aa6530989aa502a34bc4ed0d2d4bbe9128312a5c30504174906ea50f0224226527785be295a5f9c9d317e6271292ac22928a948f61c28e22a46346b48de8385234948be384850ca45b08bc189422180560882910c2dd18f5485e3849552a40b15642e8518d8e8a1d0c0459290a05340a4124918c8d2f19cc32694ff11021a5a8c4c1a1008d461e03483dd00f146063ae8332a2cf01046f94cd3a7fe0e522fbc52f0a6a17da640c7590665299e5338c8105ca334a8a8c4b71965434ea3e8d4ca19f09148c050cda2ce092c8f250c5a3c617fc8f0504ba09612ba85ec4ed21791a7634e8e1ca17f18e411d50b980d20f1283cc7570eb2333a837c7592bc1412e25683f909c938aea3482491c5540761fb846e8c0348f4301860124a13dde86681ed20e938ae8c385ff231137ce2d981b49ae312dc2608cf0993314341f14c0b8a3e302a625d09d2989297e16982e905d6297a52dc2d319320bdc52d4ba98c722ea261ec14903c930ae61e8bff98562ffc23e89b2987b30f450b4bff890e30aa5fccbf917fe11fc23c8c9e988f338c10b8c269887121c23e8cdc953f11ec54f4c3d940e11ec4df4c2b940211fc4db4b5f810e2d7a605c5210bed2fce1e789a896bf2d7ca704b7f8e6e1cf429b864507f600625afc53704752c1e6628cd325ce299a56cc7450e6e1d0c3978bf28b6316c41d44991a42e49541c2922c9047264417488c287730da41dc8825104620ec42495c12a21245e3a287430b3f00dc01a813e83ff1d143a181fd03fe5682233c7450e861b1486392e086d7023c15b8236855b0144054872f06d60cb410c821d122e17d42f58067110e3944a0982ad2672119c03c859f16ae14442f58219043a17d45a18b2706d211fc2b092208b3f1d1439e928d080200dc00c4467815201442f5821d04322c9c2fa807718162d5c23f859e824f19cc1b4812708cd245e028836b041e58da302c4872c5d0dae02880a90e5e0dac30285f50bd62c1cb088e51293e504cb0680512bd602a480e8fb1122e1f262c38b148c0b1cbc1b5960d01520dac02887450e861cbc3028bb725a60cfc05e851100ea407409f927105761b12302d3d706d70dac2fc805104361f242fa8067110e5844a0982ad2bd62c3458981cd0e8a1774a0a860502862c4451394352519245e10d85f92bd62c34588858106d2073491747c98bf2014410d82110e5e1774af78bb715b62b5c1ea92d30532121c1418ac7039a50ba363c5b303610dae1b586c72c2201440a68b148d8f02a4a4f80510d8e312c3978bb725a602f414c833f00a257c405487450bba1d5c24387c915b2242c4868aef064619d45bf85ed00d23804b238deb286a174c5af8a3105fe245c5814b7f8bba1cf4728943115b22d0c5ab882b15dd1b1e5b2820d18890dae05485e70b3617942f585e900a21cbc39e836b2c5a4b4ca0e829902f2589c1bd80bd1ae250c43638b45041a41c461e8c46968b2d9c23d8b588d8f01443e48b7f168a0f3c5b3436b8bce17a4397873d06d64b4c3638b3f86f6569a363c72f25a60a64a0e85e50bce17ac2f4805106ee02f46b8949b167e1b1c615847d0f922c6a59fc051167e11fc5bf81b9219e0e2485f4b3f80a22cfc2438b55041a310a59fc0510f922dfc59f83cf16a935c62f285eb00a21d143a1861300ee01d4938813f057606ba615cb25041a30b2363cb21041a30aa1b5c5e50bd617a4028962b2c5e121c1b58b7f0bca17ac36380509a23010409f46c78c26591a1b5d62f06d608343634c0d841a3072605c73d1ca250c25ffcca908ee33225fccccb194212146614bf3a6a205e25f7cbef1ae211ec6884bef890e11f467f4beb8ce656a25f4c1cf1eed1b1e3638c1e91bb11f405588dc97cb14e42054bdf8b624baa5e2c44f08ae18dc3334bbb86a20d2c2264ba9a0fa114a5d3c017002a08d49b94b89996a32b41e78c9a96ff072c0dc8fa508be431257dcf31022128ee26a850e89af135c287469d8c8e1a724d0c0a50501245e27494951bf523b6984850891bb12dc06592868fa305d4140472389864bbc97c46c58b6606ba34dc3d11a45167e80e94b68a7f52fc8a842ad855a268410c890c855b086c10e88ec81f3052c14040ad85d2167a028d6510bce17a42f28051174e02a4397873d1b621a6caca93d7015a14fc15680f90d42) (ReplayFast.packedGroup 6 0x3492b7ac0bf204d49d63a686c3281a49d437547fd905e1ff2b79c6350c661d22b78c6ad0f095bbe36882ceaddb1da41e0536580c64d9274cce9b1d3204fab75c5cd0c4555be3ae814507aa55bab74c67b0cf214f29bfc5c726fd5b9e8db91c1083e4692b72c6892bf55b8e14e8f6caaf719f435852a9aaf64aa4a5956e18ede189ab6fc65f1bdd59162e6939e9cdb0e8c1e547278ec21c42306c7270c192e86185941c88d30f7c034846900f1134600883aa88d30f7c034933f1fb60d342f4929909ee1d8c0248057261a49e4312862706c6170ca98856f24d637fc26886cf06fa11a4736964507fe52ac09f939b2d4a35fc0838dab17423c4c0bd88de974338dc7238e4b1c6210945d056dd8cae37bab6dcdab02fe3caab6cc1112daf01246bf446988d20df2b6ac67d08e15b4e3b885e907be01a493c86252afe4a62b68c403095d5abe294837aa92b52540c596ae969b2d3458f54fd8aee1d2243bd4fd10ed5b3e23f8870ad4b53d400c566582f6061c82e5411a8220a026aac4571aaa113a3c5c78b2a3521de65582d3191521c62ef87550b0218344388877107620a40934c7f8c6e10125d0cc7f05ce0b4c5d04c7f98fe2ec2b31d6a52cca598ab66c52f06f55b2eb648bab05d62f32b64c2e705ea32aab63c47713f14476295837aa22f447488b914f086e3f32b56c51f0a52174aa4ad6ad21f1459e0a580af016252525a6cb4f0b022d328a0d141223210847e7513fa22e44fc2108fcc84cf16ac2e94119823604648b341218fde1fac3ec87df0242099ab62c7370e561882afdc0b91d924ac4acf95faad871cac39a86b0a82f1d640a29285090e505ab60c7370e561892b5fc5930b221b2ab5ec0b105014bc6978949886ab0d5400256bb8ed61442b5cc571276a4b92b5bc56f0b31289e5108a31042e289a077c0eb01de3f0a9dfd3bf1edd41de1a69076ad6b2bdc51482d71611299e5138b1905ca2bd252dca5b14cd5ace0fe8e5e99af1d6c3a88cd6954713042598aa28c17333c30556b1a4fa37aab53cadb042e2c5a931c08b24c5201e0a28806907312cc41c5273a4e249ca9fdc5b327f558ee340963aa0f31d5483c53f38bc64fca200c68108014b6e2a592daa79f1b3c9e746a18d021a8285dc6892175567e2bd8174a9270c14a4943b789de0eda680c4f72b3d33f6b538cfd1a1a11d468056af82fa4102b2bd6572d5e0a3c14b8c4cab9b15d4ae64b21968a2c82b57cc63051632a21dfc3bf1ca159663089658ad5b05fc81a56ab843e085c56750778ae614f20c0c181031a41da315c62b1a7d5aa6aa686930d2a454a493d5f12c46249ab3dc0770c4558e6b1596391a29575e90195d6a4e759ec93981c31ee133f6b53848319f95a9e6798cf708fa33baa7cc6c929f15a96b31842b085a3f4a5c8cb9102ba2df2b51c07703d15a4e3dc87eea407074c9015223ac862eb2901c1d5038a3d4a8fbd22323ee0e2c901522387220e0c911568ba0e25a2a92dd69324b60f3c68f56a1811e038ab4fd1eb071e472ab4ec38307220e34911569b8ebe2c5ab4cc89f271e10b4209901ead2f451c0bf903cad2b154c2ea5655a29e438c1268fcc985f5954b4a8c2f0426329ab4ac215043e3052b49d25b1a8530de1098c36ad230e041c791d8ad1f010c25180e29e973dbc0bf8f4aad135a248855679acf2158288ed11d1fa610c47e2511d886a10cc88e4c418426087c620568d99ea0854614568ba26e05fc81d568982fe40dab43c28d15d10cde0a0833695ff032c0648afe98f30a2c14b8c78ad0b46f40c1905a999f333c109821f1889595e5848b29051a2b8a305d65716250cde3058336ad0750c45a253fb8aea4feab40cbc9178e0f4c5df567f9756224c5e3567d9612224c592567b838a49cab3ccb352cef0f4c5965675962628bc1768abeace72c2455a82ed14514f1e30593c6ace305140a18a269acb161c2c28d64ab37566c671460ba75e182a925c4170852492ab37cbb114820b5c5d0566d9f1e070c859566b95a62c3c10b8b4cacd30a5c1478b8a9cbf15d40ba439d873a397ab33d08f038a4522b32d14b086e3f2ab31d11d222a10bc7e25661841e2b42b1ccb89041e58e2b2fccf519d20f4c679565da2720714846565b88fe12144f556598ad6154c2cc4ccf999e085460f565796ca085c56b4cfd88f233f2849d0930382442ab2acacd1612085c5935653962628bc16b8b00a72323ec483890f09064e42b28c9d107aa27529c8c8fb120e23ac456939111d12c865948b2508fa2c825a2cb4508fe121c5aa56478bda4b3c85c5641890626b2b1bcb1f164a13045145633920e0f54485562796522c7c2418b24a31b161c2c28d48a257052c8c650318a9e40c27d3c1cd03963e9a2fec1d51ed10fb68a49121228e44cc89585fd07d9588eb119125ac4e44941c19118ac4f0e2c1c89110ac47448488a8385228d58262fe8ce2abe35824af8561ba4e20142b09c1c5210d42260e29088973b2e745308bab05c231eab08d6112ae644641c09124ac23444c88f8385226d58260e981c1212957c684281c522194f2665b8cb507aa326a9d9c75d27664f22af0c4b71a4d2e76af082ed05ae2e72af0ca3d05aa295aaebcf93038642daae0c2d705da2e7a63ec2e118f956a63a287432b4f0234203501b8022017a65fc7450e86584a652d01b083e401264eccbd194a)) (q (ReplayFast.packedGroup 6 0x792013ce37004e36540df816906560c9ca9c8ec700023b642d08125036e36ac96d81970f5217fc3d992951daa05aca598ec3075e56620dfce3702f636aa0b4ce371b560ca419281690426057462741978a964b2c96d4169804e365419583272a723b1c09281b700023b6496d801d28a21eba013cdbb004e3aa2092c0011db238dc09295231b2a073c0b4819704262ada0cbc1691c6e000476c81252a4636540e78dab06520c945c5815d156505a671b80011db20494a918d95039e0cac5bc412580023b6471b832706520cac70884a5037e2dcc5b8812528e2065a092c1251d520ca41958b71064e2dcc6e18169032f08a473141698e760c9c399832906560c94a9495331d9a3b74188830f08461c4426c8b7c824b0cac1938b73064a2dd439d873305a20b641528b871cc654cc38940018002049405f824f1d0d049612b8dc2804f0124ac040019c6e3aa401484a51c2236ac1958001024a05ec0134125805212947088dab0e8a04ec0db81df1b2a145cab0801d02f63b1c092885300561ef440c8ec30f6a1ea4acc856f02b24a64289854f2aba05a476e95410d5a098c74340019c6e36ac76a81831d5200a42528e11065600046ca81df004f06e455640019c6e36ac76a81831d5200a42528e11004e3b1c0de88530f7a20643da87a900022112014c1db2a41009eab080491c6e36ac76a8183064e04ec18d832b064a0e5ca9d8e11094a06f45648acb003a211413287a90f5e00ac014802710321e3c76181970b4a01e402583cd0776050406483b715a1145ea9d80492ada0074ab08dab027638dc092802b1d8656641dd8078824b38446d584a502f60492252cdab03da3842225c7690c490fbe76580ff25710e6e1cd902524261084923439ba00e10b420b920a86db02c4194874905020b0c70243458bc658fa158c4870eae161c147815d00aa5164440811b2c390abe145815d206905b62d185c081df03bc7a180ed1ec901fe5418d2f098634a2003ca43068a0ac4002836d00fe05b4769839b1e0a0abc27884f72ba63ce400383e31e21001e003941886db05b476995d5068b05b49458ed282db154401282af02da001415881590f5e200442b835882db01fc03b84f700fe13cc0b692f51e0905b62a08f1109ee56647778551004a0abc1d883591e9a1fe4402836d1bfa15c472681871d3a02fc97b85171bb101fe6d183ef1da6129400e82af00fe0ac422583450b32155479d825d04a605b46ec434580fe0d14158444b9b4604f42fc844b1e72145630c8078889746446e788031e0a1e44af6953d1c3d0fbe03f928b05610d162b88e4d02f637f203fc4f309ee1454769807f1e0a0e94290836280ff1454769807f0a8e4a2c002407f9b4600c428a8ed3003a0abc0ac834514ca01fc12e8f3a868b4a2c004407f8f5220c43d795db1dde0d142a68f1f1e521164225809700fe1e041f7802b0c620d546fe8e750ae24bdcb5c444b9bb2002422593468a2b368c00e82af0aa205643d78801258e129620784a515363cea252c42b1e510abe2528515055e156472681c90dce3ada2a0c4f71e2232c41c080052b323bba28bc2491ce90abe15785159c3e06e472642af9e76097415781b71bb239340e58da30072558a252cf39039a3932157ceb70392393203fc07f00fa0aba158c00503123932157ce752bba3c7a132c02f024904a606d8094824b049428a85132502065a092c159024a1ea428b8819032d04967d08158819b129424f844e814f0a2411486750d861d34326947d0f9e22044478df92b6e1a6437586e9004210a42a080a70fc649ec15882af024a03342d181c50fce17ec04d92bf0f29029e32686c30e9a08a4144947d111e1ba42dd86eb096219d444086990a8215fc3e78df92b6e008404b8121023221fc130868d0fb20994750817f0aca029409480a70fce17742fd87992e8e5214ba4c2a101811e6621484c3090e026c3cc858cae8f2d9458997458ee2188208cc28904520462a3ec7d50fbe51f2a4fc22924f60264a4f87e2ae87567c037970aa8d7130c0a1946a8cc3198432c853cae830cac2f98748ae7f017408a573da6e6189ab9dc56f06ed5cbe06f972eae730c1ca0e57378a6219b201fc03f07515cd606b811087431b4c29e83a109595cce14f833cae6318dc995482f869e15644174633ade618dc319813708dd5cbe06d801889a3134429e572d80d24a629f8c0e127e11b5e69b8d390c963492369c6d30dae14f2b95c06907915ca602183aaae4f01a499f57258ada1a0429e4d219a46192c690482f8b5a14f2404c82f10115c8e29485d490c320fc43057218996142a9abc43d26ad5c7e01d8018ae3b00d401d9298ae37022400c57198ade0df42cd97178cfa4caab8ac49b0816101c34094309bc715446f153b7828a4edab89c3290cfe1d229f7c5c527dd55f6022957cae2302cc6f5570f87be019cb8592a2ae1b164c2c8853c9ec3072c0dc8f609f3b09741258fd69f333e647ce83851f595c2e2bd837aad2f1c7cb4b57099c3a0e2c71156f98d0a11c2a41c2bd290508162f592a32df20812b83c5290a42166ab82c63d04715c0ea6c859a99f333e4329864d19ed5c06b8089fb0c9e2872b80c6530c9a27e2ae2d5c525455bfe03592e5254518ee31f863b0e915bf634087490c7e11cab7dcd2f0c9a34b2b7cc06b03655bde66d8d1706d2) (q (ReplayFast.packedGroup 6 0xa475981671e5e01f42a5802f1b3e36ec70d81c5001a3cacb6d8e4703da17fc3db85be801b00349458000805f00bc723416d888a1e12017c1671e5e075400e802f1b560c9c195817b25b61ea43d788190f1e05b470d9539287e3c020b3c00d2ba60002017c0291d660c9c19280e5062600bc797870b02cd00be19280291d660c9c072830f036e0c4c36f8dab00fa152c0178d9f1b76386c72381ed02f61edc2e0402f838e0c9c7938137027604c419480eb1ba651c40178e70838f0c940148eb3064e0394189870d02cd05b60f68eea80fb0c9c19585a30b42386ca9c8f00805301f40148dd3048e54cc738416394be29b452a407d8052374c12d8f3280530c9c1949471048a39c2006c00d1e5e0d4c03e80291b3e05860b18d7e80530034797807d0052386c0b3870b004a36ac193832503860c4c0728e470f16378a03ec16100fa39c20b3c89d1e6505962a986190ba1058e193832503be547a0b0d5331e660c9c194947111b900361938329113a3ccc006951d1ce10036006804906a635fc09b813b026200be12080bf1d3100360068e1b0b4615241a18dab1b3e007c0e3802f02c20394a8d81630f0d05860068e1b1b3e0914759802f038e007c2d18549068636ac0b0816390324cec775822d04561e940b2877682c30c9c192886702da1b7c189400d801a01f61228eb2801b0cac19395391e0222747998549068636ac1948dbb1b3e007c018839d1ba601f400689270e1a3c9c0758433149a294496381612759003644e8f3306560c9ca9c8f011b76367c1ce8dd30b42152400686311e32007c09b813b0262044421d816304863a620b1c70d064e0c94b788f2b062219a40db868d2db605649938e46801b0cac1939539073a374c03e8dbb1b3e22747998dab0ad23ba40b1870d124e0394006816702ca290a006c32b064e54e47808031003e0d0c006877710421e1ca598053075e06dcb5781ae94870ca41958c0e924f0c9c192831282c7374c6cf8dab02620ca419581111e4e03ac526816314a10e76780889d1e661cec0988dbf095a3c9c8078f19091a10641ce48dd84ba374a44ec327065209741258dd328e239c2440c52b0a46166a43fc309067d21e6114915690e313d4a11485780924be2429c5230ba118c61a1858b0c624c5a34fc2b7047d0a9684190d7054a43a21e3c03b29da0f1a306c7550fde1fc444188730c1a1a7a422c21f2add20c63a980cb097a36da3f3c75711b91f76b5685968f9f1d9c17f833e8f7b019ca1392890be64b923dac51f0a5619b23ccc7dd10f1029e16f80a68f2b06b401e8d108dcf12642024653adf6194cb2546d7932a264c00c469b8e7a397c13f42af84260aba2fdd1cf238e0e248e245a58a6a149c2ec454d83823d7a213c4231616305c10a8cb688475aac61b8b368207142c213810909e25c84288872d0e66108c0814427884e5c8428584d50a221cb4081873326024f5cb5d93d109e202cc1b0909d08de11c428b813f1c0201c4033854d175a2f645bc8bd1042e19a4b31454d8bae49ccb57949a8a83052493989288a2701e409a80c0884f5c8428584d50a221cb408193012d764f6c213851300ba56ca289d09d08de144c28bc09117ca50d2289c05d021e0c04afd9748894b099461e442780ba5c8428585110e5a040c39984f1084703fcad9846f07da14e49ab43eda13a11bc09f808929c10ede7ce91770492402218dc427000506f68d291b708423faa081c5110e661cbc28584d526024f5cb9096bb27a213c41b081bd00ba01c402b810d0206175c09f81bf0b3a02bc05883b70a5a14cc29285370a76082422f831a876f0064b5281490a5e14d4293853906372edc49342658a6a149c2e841bda7a24f5c285831b080e09940de93db09aa0d84288872f26025c84b5d8079076e019403481bf07da51a406844078a6614942e843ed8b3a554c0db80e50216101c617966307d9101eb08889d1f32153ca3384230dae0624a578d2084cb4f5c28584d527a25aec18d83610a221cbcb90859d076e09921f6cc2f19d233e489443b7ab62549c03483c90a3e0df218dc5110e5e142c26a97212d760edc18d93d70b3a0d84132c3c706f209921dbc50b09aa144439793d72e425aec9e883b72afa0f1c1bc866906c216741f686011a96352469594b519c50ede0f281bdae4206f418dd187288a0e9a12fc5290a4216520ded3d70a164f4426a85110e661cbc98097212d7613c41e3859d06f2175c1b081bd04be09961328cdd19ca11e466d4265894a108a0dec3790bae0d841328405080e14c431b800f011a022403381b106360edcb0881bd17d10c6e64d8cdb188e598a132c5d704ca042c18d8cdd19ca336c5de8ce319be11e4afa83e7248d0c6e21183b7094a480418d969f1a960bbc65b44a588ee121469b431ba4025a7c34d83d105de32b2132c2650bae108c18d83b7979e2f6456f83b6884734946968d2b1a2e11fc1dbc3d124010c6e1cd81cf063634f46a48d1f1a6a0f9c2428369244d0c6e2de8d391a9a348c34d847710e109962eb8cdb177a338c67385bd0735097e7d28fad1f3258247d741bf86f20df41e38529075505a614982eb0c9a097a05ac329016a4a4433f827c824b50d40874027a6e61882000c1bf1c6e009c252832706562b2401380011b4e398c71b84a506520cac1148ac68003009c09280010092) (ReplayFast.packedGroup 6 0xc946f592ce8c0314bc294806900f20eacb5883251b5655dc5658e470c6207b471044a187fe01a403c84230446386c0fc959f069a02cc250872d0e7a1d0434492991bb24a3439186011b760cfc08093b090232b6c5b582111585180603480792e4e204430080d901c2006429a92ce8c031444a9c88250c02243c5b38b1715b628cc6f583d5067e37dc86a814316c20b445b785ff2649209658a8c4f25a52046a9881df2d620cfc6fe46018b02180486a848715ad1c8e6178b2716522b8caf7833f156a0bec6fb8af7014e2caa250c3ff0846576c1a6872309411dceaf78ab48e47109c58d8069064a02cc03c859f260258cc70f44a181660ffc03480790846386c0fc95db069a1284192859f2656023400c890b11de243c46f85811e7915860a187228943108c21343ff8846088c70d81f92b3e0d9c1a696cd06f20dec28f8577094201d4a7083ff0ac230bc58a8acb1c8e2c341e8863127e620944088395090a4cac1fb8b0e8ac3567c0fc8e1b0446108c1bc837b0a3e14a42bb84a100ea01c4032834d2d9a53841ff813b025e14acaed93010ee61584059932b07da024c1fb866b1c491586b3b8560981f0f4c58e477396ca2d045928b6715ae16041e882111e6e2afc0da8df705f62da406894c305ee47821ffc3ff20e24c049959697292e0fdc1af8e052d1a120c67043ff8ee6303c667850b02064cac28883ff07ee1d942714c0f985e161c27c8487197a48ea3b9ccd5042a308a250c37b0aee0de472896cd0846576c1a6842709420c94059932b011a00642cf96168dc7050c25b938089430c943b993110a1a128437d87488847088c70d95db069a0ff4211807507be4b0cb66837906f615dc60786e31615303e29583250ee20cfc3a484a10df2009a371c2231936108c1118e1b03f2567c1f08c0f196912860598749251a37ac99084a10dc5303eb4b84871971108e1fe82231c360d343118627280a1ccc21180690f5201e401d953113265ac2211c3fd1c36189c3b794050446567c5858b8920e1088e70d822308460ff41e3c3e12dc106fe1ee9187078e4fb41a6927d07ba01a49de872f0e66303c6f581be84470cb411184271c3607e41b383fd0c4e0f341ef8d57028a1d7c73182131872128c6134e63965a2b3c59c8b1b27e6121caef4e4d85b2514a723d6a716d5128e243858719a5088e2118e1b0946088cb668e3780d20f7c03c42239c36128c399832d1c6e188c03a83df06f20dec946877903ca49ccb0a82229c6f567c0fc8e1b0946186c03c806906f20d34a70832d1c6e386c251861b00f201a41bc8f312b661ccc39695db07da030271bcc470541128eb3d80710e661cb4aed834d09461ea4b6683790166167c70fc019011a4caa251c0710e661cb41a6803b2a625ac4297837d251a128c9954e1b83f20d342ce856f2b325c1c1fe837d0b3601a43d483df0a4e49e43998e112e224b3a708c06900f1355e61a82131669306e5bc8ab7042a2f625bec2bf0db92dc62bb867d06f9125e2da82bd036907e624b8db103f10e865978b3b25ce28aa0fcc3a1077e1da41ef95990c424b0c1b1837b06f22df4b6680752b3e576c1a681672e2e569435880bf1836367c2e686f10e9236ac1118b7103f22e4260dc0b32e2e103c60d96df07e60064aac802d036e12840008d7f2aae007c6ab44a1a51a1d2406e932087430e8424bcdb1084d0e863b483fd0742189a1fec5e91ca10e863b495db069a15bcacc859306fa01a495287a90cfa16b4b8b80792a62125c1fe84a109460e8495a8dab02f623ca702d697071a299265ec60b185e0f3c65e83d51876084c2b04dfd9216237c10b88ea8b5316a42d587489b7736ec5db4223959e088c55b4dd9801e004401a4dd38a3e55526e1c55129ed36ee15687b69b471a2484d49278bd6249a6cfc5590c6e19b26cad02704963f7a69cc253049e47ba69ac1fb286633aa690c72d25a509d613a93c09a3f1bc437b84569a2319fca724cc78ec21ae265bc5a90b5e4f12658c18923d5313e14c8c4e995b1484aa24c85a9060ce43a44c4f95de37dc15041a9835217bc9e24c0f816e13d40468c0f0a21311e2a58093256100d61a680192e3e00d2620c4752c4930de3b0866c983719f480e46578cae197429e4c17860e0cea607c72d08dd10bea24842f1fe210ac7fe442f885a10bc8e94be985ee32125f2c72f27892db692e90c496af2d5c56a821716212bbe5b68b0316d6029c5774b59890611d45ac4b8ba34610548d44b7d8aee19f41bb4b75831205ec83f4b738cfe0a025b8d69714ca104c212842b02f60624839907b251e4202568cc41183608546634ac78ed25cf254dd04b09c120662d7881894cb06240bd906a807f01a401f4035806a4a62528c5450aca4f8a521c623055a1764493c7630c4d23760c49664913b1cb439e862690cf17340f14821869a049240ccceb035e00f410447c98e1248123dbc06704111ea603485e907be4a623d2c67d08dd1e2e2b885c08f0f16bc0ee8df08eef1d8c9cf46318b021f222e0c0b125c916fe0e481d303a23dc22a5c6892755152687382491fa50e9e16f822928e6533ca2d439d820a138212dc5932dd1091eabe936f074d08b629585230b2908ae125825904ba3f520e3c1c70492095c8b741c79ffa09147f141678cfe5b8a03ec4bd28ad00be3b6973280531484b9b400d9b56)))) (q (q (ReplayFast.packedGroup 6 0x527c4e0420384064f1403382090a7614b497282991a420ad419d49319822308c46c42038e5e4b4c19f8203017a07fa101d48f0405247647e89f50b0627e2101c06704061cbc96985eb0a4a58a4296927325ca098448e453b802614cc18b81b317ca0cfa203c20100ce005c009853306960d3c1a88995261637dc60f82ff03664f14203853b18261334257870d0146565c939961b26aa24c229dd30b05fe004c2998df703664f143a1806727ee1d9c969832b002e14b407195af027d101e98582ff002614cc6fb81b3277614942ea427185e64c6a100cb6b00ce004c13894d30a7609c41008a2d261a14dc29280130a660d2c1a8829b0cce101c17e81b327764f1463b82ad08aa5c04624440780ce004c13894d30a6614b419f833b0e5e4bdc9e28953036509c62968c17053235da100c20100ba5ce420342019bb2019c00985330a5a534c10093c503660bf44a992f70675080639e872f0e861cdc969833f04e204141004dd980ce004c2968d7725ca534a6bbc06729ae1cbc972820892a70bf44a941c78456071a203c307261a101c0f44d5784e64b9248ec2991239348614c80b11a4209f26a5c299016251e26a4c5d524e5344e3b392d2999f39dc4b14cbd86124c4264bc249231d324e1a58351249a491420c92109437324c50b875b1435324e3aa8757142531de29280130a660bf418381070366174c939892a989f0c2c9a54c4986960d3c1a891172262453c8a1848d13dd308e6118a1898730d3c1a89461094e04bc39b9288984712dc5074c1f802614cc39b86d103664a22609c34f06a2564a608cc11097a130c5054c1191a212d44674b6f96de131426189f296df232c25f88d08997132c5164b6b802e004c36b4b618cbe2eea037c5f5069a0d3c03783ca96af0d2c1a88b5696bb19f484e4b57a486483c20f924e960b0d341a88e7a95df0d44240848508ee285c560d7171401294e1a583512486483c2109020946b17a41e14a2d81ae5182508c14505b24c9238dc06f0e35254e932833e804f147c2958591004d251e06481430eae11f46fd884d1092212c44187df25da42940798243049a52c2420c6c125821d3432588412a6d237e14e93b4909f2acc1498ac2904b1dc414c92d29043589c4098b67090a2d2a409c48709022d3a408c2d928e9203e9e6945f06f11dce12c81c68d2f517c72882088c031c0c37b87488aef531427240358aee4f3498e80b9023600d4b85936f2b9a5d0caed834d08de0cac09f808d00825a922bbc03528be39443db44a38c76102a211c6250c4e15bc9c243ff852652f21cac3012739088e41b8a2883f30f7c31141bf8ec6556208dc5770d120df2069c6f92ab100d60fc959f2bb60d34111842307fe00d41ca80d309461a5c08d8947037e307a08dc0692b8637dc4a98c490236304c053860118211a5e6dd95c31702086c62244a381a6309c1ca80351c36567c25140d38846109c01a820d042a0e541ff80690846567caed834d2b86034c6018a111bee046c6bb8c97014e31dc300c0b10532348413f40d3806a083410a83950846386cacf80d31792128e24396968943057482e40d3806a08541ca83ff00d2108caed834d13aa046c2508df70eae576c1b3805901a601e41e686010946050c54546019a2632243ce8a7a894337dc1928035042a0e541ff80690846567caed834d286e006493e813f011e12846898c89014e31842b0c29926e1128619295db07fe01a409f80c31bee0e543ab8035042a108c24384a100922a2c6a58c9305ca1582250c7572b3e576c1b3807909420f341be84a30a96050c52982b18cea0ac21cac42303f235240fc8035042a30e208dc32505f60cfc934960e806b108c0fc811b1022108c08d877307fe00d41ee86972b3e07e46dd8077079a01a4aed8395101e2cdc19295db06ce208410888df0c022882407c32506ce236c5608821143e180617e80d50c011dce3b98b268d2f2d9456b8211157d0e56acf81f90846046c6dd83ff006a01dc1e68069166e1d5c24395db06ce0d342c08821072a204c427850109621a5c50f821114411a5e192930d0bae1a5c09694350f2a1c8e93988da8d2f4ae4088411b87fe00d41dd83dd00ee0f340348423044607e408d8a23084e567caed83671bee034c58d8825101e28bc5198a21144a28d43ad87230b02178434b8299217628b2407caef101e2d9a577c7550b02208456b8b6916021784053869715da2d5414c90ba9043050c41048259bee313c4128aef0e5a3db2511c0dd231120863ad8581090e334a069c32500220c1c0698601a572208208dc3ff006a0f7403b83cd00d2108c0fc959f06ce0d3408d8601064a37dc94684a52e5e50d400c80d9011e152c5778a230e462cac514879d15ed288e5b38ad715da2da45178b5d16020c8c2f084eb289d1c8e3918a33101f2c143ce8b6e8e471d6c2c0848719a6050c318ca25146a029c511460187fe00d41ee8077079a108c11181f906ce0d346178e471bfa18c43059079090e334c1ca9671102650d49fe8111109e12c4280411b87fe00d41ee8077079a01a4211822303f2576c1b3834d06fa2c84297927d0942391c5ab860b20f230bc339863119a60e5408d880e894314a428f83251bee04fc2e8877903c900d61ff80690846088c70d81f9069a01e4250837d0a5214bc2b98035253237640578601185e) (q (ReplayFast.packedGroup 6 0x3e0a0b4c10b012e0b442588b6b05261d640a083330fde1fcc3e9879f02d203cc3fb847d0fae312450747d5922a02fc3ea47f7869e0d449c480f313064fc44fe47d785a212c43838891099a234450580f38282032c07947d5922a0a0c29b852514d61c343338be526b21f5c14f82d116d631244fe8a0f12da516c3ea87eb0fee586450584d5119d1f5e48a8a6b0c8e1c3429b85250cce2f949ac828305a20a7c5b588b9112a28243eb945a912b12c4ad58c77112a22643ec87f528b6586450084d5119922e625889772b5631dc4b8889909aa1fd4b0c88b88faf12c43eb887d13be31de36087530dd531261a7835127e2133c1894be594d614dc292870d0cce005c6244915873214dc00b834f06a22f9463b823b047a4fc42a78a071a2219fc46f844929c613822a7c537002e08f415a82a3069a153c48a8c931b9637647048d5d1ef609447a34e09869a0d3c80582512355376685082511f75372e1a5834d234209447ff4d778aa24b1a649c45919260d2c1a7835104a23d2480090111aba3ef22a7c537002e08f415a82a306960d3c1a8854f1aee11649198fa9219635749064d7786960d341a7921f1f4647f48618d5d806200742a881c30b4e35dc1ae454f86960d341a78d5d0a9e094c8d58f7b2142468401892c70386169c6bbd55b0ff1357622c825319270d2c1a7835123623df485191a30062070c2d3819907064b147a04c77869a0d444e68c930892334c1298c7699a70d341a8918308b245f25f2c2d1096214dc292810b09aa133c26c8a6b0cce191c5f28c93141228044fe875111be1b044b486eb111e1f7ca39898305fa2dac14295aa97cb14dc00b8be499270d341a88c2304a231de8ad845922b9308e1a683511fba11647ec4be591be08ea1ccc40f002e0d2c1a883991dae5a621ccc40f0a6e14941cc49ef80be52da4a9d0d12ccd23f6258834b06a2138c46389cf13be114c0a080cb2482025ca1e43f187e23d6c0e5908e87e306e40e18f6a82af04cc3a441558482089c0ac85370a4a0d2c1a68155048a05340ab82490496372c1f888fd122a1c348018feb201a39d433386ad20460e146ae950c91fb5bd46ec43f1849205640ab8155048223f405f834b069e0d448d291b7236646ec93783f091fb0d2c1a783512006113c80990192042123420c88fc87e338241f849158892308a482c17d030e40f2435c0d5058d162e8eb838523d505664d4890511ea05641a6886b0b1646b47bf838125ad21ae1a5834d1f3201dc529458b817e14941a5852d06a2166c74e86ad08a505664d489050b160e141a78159122a48da0acc9050aa226a42c583850702007c47a8159001a00c40278791100621ac963840f12a602fc74d91b500ea0fba4a9c40f11ea24140ac89a90a6e0d2c1a881bd12a639d474e95870dbe4a7c928458b920a007c1a6834f243a00c40278905069a154447a91ad06a2489c3c888030b1602fc80648f593520d2c1a688f513de588a529d20107020e3c91549ef935223d41a69121122b1494296834f0b3616645ae87a9139a0da44e248f5830e23d2482c159122a24124f0cb0513992456207834b13c2400c4a989151ce927861a58c23017e472c12791a4920b0d2c4828241049231da482c34b22ea241490a825d04a635da482c34b02b224148018537002e149411d89e116a6094414e91a493c30d2c0ac89158e1a095c8e549058892272247ec34f06a227bc6098a2d094e27ec395850d16dd05660ac89a90a4a14b41a689e114a623f42bf85990b361da49eb8fdb25a62d745b58291121223e45f283cf028a1d7c66948fd94a60d2c1a6834f06a23a8447e8c9307120e142a3818b240247fc9038077091a3e6448294671826131448a48fd94a614dc292834b069e0d4475491ff240e4844246818b11fa24142268c13094e4ccc3334ea986960d342a880252c460d740c393f49d430d2c1a6835123f2489c9158551004a10640c595d893c305644d4834b069a0d4405f844f1d3a27848fc9227083227224f0c34d06a202f4236834b017e113c4f08c93070a481c20e900293c323f44f5836913c201bc9cb96969d3b0d341a880bd08da02fc29b80170a4a14b42cc859b1fb61ab414e8953047627aca7489e094a714941a5852d069a0d3c1a891a5235a46cc9379231004a0e042cc91b50bf218646e791be82b326a41a5834d069e483c91492350aa200941c0923900ee3eac8a28031009e1e443c788030f5e0d740ac8a53030e02fc8dd4e878142113a73ac5370a4a103c33689529ce34f5c2704e6384b2095c8134e47805e2daa710cdb116d5387e05f84529c370d2c1a884d50899381633394df0cd93766966915e9b97465c05f8ff69aef0d2c63bd1a5017e400a624c29d0475308e00b8ed6983f149429981b71b9652da5f2c90106d223e251ac4530e1a113a4fcc5e10bbe253403789c493eb19c4339909d1399265695e835a92f714cc2ea495386960d449c79215123b409c210924891b315fc310453b91ba525224ac0132926459ca55445b8216114a203c45b09290f6e1a6834f146908061a6834f0bd20f6c1e1419b8402101c0cd8994840722f446c80a71171066e29b80170406066c11e80670a4a0d2c29683511b62348433392e527160824397833f25a60b4414180bf08a65c0472a834b069a388c1db8e1d070a24744bd895f1186) (ReplayFast.packedGroup 6 0x1d3c3ab867309da223c46788b3117a22d406786c905b6064c15987e110b617742f187f71191223e4bf89cf05ba12dc4a348378a6e005c29982ff29e622549a54827828a0a4ca1d47f7869a0d3c3fb48238eae37ea40ac21902b11d3e18f832312891bb62668c1287ff0bf443543999ea21d3a196d083038a43ea0b4c3990a6e14943338a1d07fe0cb4079834b06a2056422981b702d10ffe079834b06a22dac149815908a61bb40db82e701420c648cb439981e60e641ff47d5a1722fca3e9c34d069e0f341e790b913d11d3e84181c31ec50ffe07983ff05ea0562376c34b06a2387a360c5250a5a166a1ffc3ff0a4a14dc3338a6b02d32dac0098533033606c42928169017e4a0c2e943ff8a6e149433386c106960d44376874f274603cc3ea820f12aa0ffc4ab474f8dda14dc29286670d821f4c3ea82190e9d1f5607985370a4a14cc296893b07fe413a3e9c0130a660d2c1a78351096211540508c1127e206cc61c474f81e62424a5e829312211bb629b85250cce1b040798bbb09624d6c4e946c18a4a03cc009853302b2386c2ec89ee8a9f178c524447984264d6a23bc297106d101e3b783e10c490e660db8158839f03cc0ac416981e6254c0ac40f3960a05a41a5835108f21f540e794dd11a2153c226844f104e191c04b8a1905ee0e6450984071262282c079879f112e31dc71040f38ed203cc5498b6a880f1f540b481cf29ba153c4138a1908f2234417b83510696113c04b844d0c8e14dc00b834f27e2261c11e935912e208a493d87e30fa637e4143890887331f540b481cf29ba153c4138a190dda11e4468839909da14dc00b834f06a211dc3a7840727e2129c4c3823d0d7a4d644b886772881101e3ea8169039e53742a7882714321d3c23b847911a20bdc1a8834b089a191c376839909da24c450580cb0d824cbc44b888f102a101c3d3454f88f2005c3ea8169039e53744f9854f104628622a7c7d502d2073ca6e89f308f2234400b8c13141612ec2a7482396de153a0e7c7d5039e208c4e948cd850e2b9a413c16916c10e6623c816906960d3c1a888cd073227ac226844f0c8e025c4118a010286209c32f8a0909861d4417b963d13fa4fc44c18aa528aa4d641148968904f0e644f58c2b10470d440b4834b089a14dc29294dd244a199a1ccc479119a05a429b8525069e0d442078399140252142868b6b29ba1d2c39587650282281c2538a090cca27f417884c50c96492cb1e454f814605a41a583510a0f49648028417241111e623c850702d2537448a816929ba25b40b494dd0a0e153a23cc507039f11e40e7450782d20d2c1a88e8687b71044800416991fa274c0b488fd160a30ac4e6847508f626bc6d88b6b1046141c1e683db17e5208e14888f08a0f12c45b5875f028a141c42a87f5276e540441184d9138105a658288fd185627340b48a0f08f626ec7108977104e087c4784977869a0d3c1e683d3217226aa413c4b1065a4ee4449882312ee209a507c8fd160a30ac292852d142626dc2cc890906960d34b118db1043e2daa23cca0f137e11e44d74a0f88fe5b1a47eca0f11fa05a2507c9db160a273423f89a892ef042446f48fd80ee5aea461cb8b0856104c8dc48b9825a0302413c28512bd1fde03483ca8faf2c145004729872647ea376c31d0646066c4aa44d383d2079417d81b488ef177c2f089e700de25520b4c7d713c205a44d484770dda134c4e446ed844e26a423f84ed11fa135426388c713b6273c4ef876b26b25aec3608963079a0c8433b93d7277a275c4e289f90e9e0da43d387290fd6209c9f9894d03360a14b0c4399890226ca0b4cb0502d227320e7c8b9140d05a60e787f712ee05a446384d913bd05a60e781690fee283c37688d1073211f446a46ed82d2073c3fb8977141e1b7c20788c30dda276a507c977118e12c426780a113a6273c535810f0ea21b0432380d50dd625fca37888e92ef274c23a89c88ddb14dc00b86ed0476028446f46ed8dda09642248cd2918714dc292868d08fa27cc05088c292db2bbc23a89b68a9f153c4f947f78fee23f64e4847713511fde26a88c6873300bc1758b6a839f0e644f0847908fe25b44d784d3039e0bdc4e041cf873227840b487f712da1a3429b84d3098e277c47e80970892073c5b5864d262a521c669496d87322c145ff48fd8a6e1494461c66714d522e6b2d89b287332c141cc89cc912b0a6411d46ed84ae308a1ccc6ed0fae05a417483988ddb1f5c58281690fee22e426984c713b6277c4e786ed0c8e11240178b6b11be258c14288948ddb131c269834b06a2114c04b8e47039f273c06589df0d82039425881410ea623f437681cf0b7607a449548b981ca22e44e4801706a2103c461841301463fd248ac9eb15de26ca461c34b06a2105c21691c891730d2c1a68351239211648e247f7869a0d447c384591f191f5e58289d30fab273423d89a887334c445b54169960a0e640b489c88a9f11ec4d741698a6e14943ea868d02d229ac386866682d31f540858169119a11fc461416988921f541cc852d02d20cb40cd854f02f202fc29b801704760d2c1a683510fae1a4c82391591ee6456c8ae802b0ad20e0c6bb845906e51f5e29b80170476458c669828912d1153e00b84490a6e0a64690823d2a0e153c15a82fb2c9a282432687d7052a24023ebd0a90386))) (q (ReplayFast.packedGroup 6 0x1d74ae340178aa61742009c0f302b206dc009852500c617e44bd4013802e1a340798155036e018c00985330406066c10e82710366452487081d3056a441a138c0f312a5080e07981b7002614cc0d88952839f0a7c6274169876e48f470e4063892a018c079881502d1018e0e7849504e214b4972849f00c614b4972834d1fb64e2c9eb820312e20d2c4b2420386a20574101435192aa253c1a5c3cf08c5080e101835112a9080e101834b069a118c94287ef0f7255cc0c743518406005c1a889e726ca1f1c3ec94d51581018e1018017069a257c7ed938b1356252403185e302ba07dc3e387d929aa2d744d9449f96d60d3c00b41cf8a5a14944dd8599039d1256138852d25ca2434473938b11c223c41a68fdb11f2178c00b80f306a25c5c9eb890110562422239c5e31055118e10180f306690d3e3b48a92866b1d7c28d428d83b2520a138c017040603cc0098533053a4d640b380b104e205640db93972776019c0d982c11d3109c64dd8017053a0d3410180f30a4a0d2c29685992461080e07988f484030f9c72241cf86960d34b1141699c42005a037c7510a09005e100801713b605a4079834d069e0d440e7897f1392274c24f89a9118e4fc406586c11046050c26e884b098a4bb473b80b312c611cc33a872d04e201ba0e7c201066a005c4ed816901e6004c299897f13a6127c4d48327285a035424a86c1138a2fcc101884d1076073c0db81b100ce4a344e6828d13ea0da4231406f893e032c19a801712fe1b4410089d302d227244ed892b00de1c5438b86470b9a228c2c089d6898b03cc1a8828d2485080658289db01e60d44262828d138a08044eb8e551352160492244c5898a0a360b4828d139113164d484c506d22732262c0f3069a0d44913449f802e0d3c1a8897f27e2273a146c28d24cd0cd60b489c9051a14dc29281690cca276c4ef89cf0c960cd41f389e0866b03cc1a89248851b005c1a7835127e225fa101c7570a01049e368830326c101be4ed82d12705005e4ed828d0a6e14940b4806f0cca03cc1a68351002e049c26589c9139e192c2628e772c162732093c127118d005e146812700de0a8c4ed81690a6e005c24f88d111960cd45b5823d1a42080a24fc9d309c628b4146816913b60d341a889c9139e20e44e68e77093d138e1a7835102d201bc26d952f13b60a344e489d3066a2dac00b8d4b098b276c146849f814e258a19ac6c3028a2042146c06f13bd049e0b4806f13b6127c093828d05ca273c4e4884113c10a3603780e502d2049c271849f0a6e14940b4866501e62d5c4fd4127824e0cd435e828c893f277c26289c8866b049c24f83350e6a0a361a78351094e127c28880770519127e07280f300260d3c1a8872b094e056496c828c866b01bc18f89db02d20d341a78351066a518425784b10e6e1fdc27589df139227143a6864b09de49d4375819110fa4f144a685e30d3a216c73b8502866b0d341a8812d08e604c427983350962127c3a485dd0d3b01bc4ed816913be27244e6874d0c9613b45f543358a1a049e0378169066a1af4395812709d70b4416b833f16d5049e4ed816913a6277c4e4814328e901be093806f182612c41a88dff13b613ac024869d16d61d640a082d70f824bb43f68293066513ae093806f0d9e304c146c2a301e60d440ac8c1f036e0b846b9966c824f01bc1a88dff118d01be18f89db00de273c27586c90dda1d3c1e680f307c2275c4d489f9051a20f4414812713c11d3e376806f07ba2712376d44300dd1a760098df700bd0a363aa834d06a227e442c86730cea333c4e6406f939e01bc4ed81690a6e005c292834b06a2274c360828d16d627245d084dd0cd6028c3279362851b05a436086c909d61d8c18f89db01e60d341a889c91072273473b89630cea0a3434e94bd0b9a0b5449546c18966272234ec7572726213442488830f4e2bcc2ee88d88a0719d44b1406f854601bc4e284ef14360c7c4ed816901e60d341a889c913a6275c4fc89cf107212cc1e986c9139a56d473b884919da258a037c0f30a4a004c299834d069e01bc85c81b502b201dc0db8d48892b13dc0348494866b0d3c1a884af2af2129a0b4c69d02d21bb450680f3244a285c4df87d3066a066c5b589571bee4c344a0883711aa262c0a180cb096e0bcc364819325a2140a19ac0f302b203cc34e8169244a285c4df87d30ebe4ea442a87f5028a0b9c19a821912211a763eb869d0e9e1b0458281691366149429689010b361f8c3ea80f3052e505c42282190426280c49a89510ec659123f1c537002e066c5b58df71a4220dc11e47d78d3a1d3c3608b0513661f544b486751202161c158828f12a24c640cd47d5869e0f3c1ea89e30f52280a28dc51b27511d3e91281688d831f5c34ec169244a0d341a7869d079a1f5234ec169244a1d3c4db874f02d24894447869d052619cc07988d1112a4b8234ec88f0e9e05a437680f30a6e005c2928533069614b41a6819b16d61d9c6fb86c1112224ec41b88d114162554179823d130e032c364819305661f8c44188af0d3a02fc91848af85064b4a34ec0f30d3a22562c38908911f05a41a5835101421364227474f93521d3c4478757028a19cc0b48293104e51643238587115e0d2c1a880a109b21152447c0f30eae4ea442a87f528251d3e0b486ed03362dac6fb8837261a) (q (ReplayFast.packedGroup 6 0x66c4698211029242120cdc1b70296052403e937b0a4a50740cd88be83ef0b8436b41f5836e052c0a4807d26f614940cdc20f02cb1f04842407d8a4a01f40cd819302ca06dc0a485a503ea42da0cdc19b00fa06dc16f8525029225e410785a52be107d60a4807d039a16ecaf8419b8336052c0a482c701aa01f40db901a8337059436b807c82cb059403e81b705be052c0a482ef05f21dfc43588be82cb01f416f814b029226940b282d505da263443588d682cb01f429282df134a083c0a4891302ca05744ba882b284a26320b2c07d0a4a0b7c4d2820f0bb9054e169815282bf25d40af88b711321fd4920415f916e256434e815512d5054e142887881ef14940a381491f863ee40f68fb4818b14940a581470292426486c81ed209101f603e82df132501f6062839700fa0b7c2928535028e0524479821301ee51a40f1805d04ca3cb43d4968902ca4414acc91010762270a07bc52511e6084c03e82df0a72052c2938535028e14bc0a48943123e03dc3a990371c6642140ae81f302fa246c198854b0fd624cca7f86730247059c82740f78f8e2482062c07d05be0314091819b02a60b7c0af80f7002214d40a481e322060ea49ea82648337048c062807d05be24844a188b1123e0b640a581470a4a236c35e815d1236152c4998f130a4e14bc0cd85992d11066e0098539002a149c29a852f0ede0f8451d94a9125e102c268893707ce4772091c07d05be14940918f131242250c46d891f12721d4c16c84e9028a52643f987eb0a4a0c8c0a58147029240dc84290d902ba07cc0f882a9123653fc09581998ce226820afc6751e59054e33a88be82470314a34805d118903de292821328d2017445640c78296051c198949905061fdc48340c580fa0b7c29280e51e5a277417884ed0336048c06480c7018a25e447488a9130a14cc10984c30fe61fac3f6879f0f8621f407b87250d7e07dc0fa815f03321efc0a9878081ef1d4c292814b02920cf437585bb03ce012407b80970455066e16f807d01ca3cb44ee82f109da051c0cd87e50fe6225c2998979133a1b0c93d87510286130c375824d24aa19344ad8167134514ce29281490ea60504920821328d2078c4748907009216ec9f0419b8f3e0b7c03e80e51e5a277417884ed0292066c4ce87a125f1066e3cf84ed0296052429992410fda21f40cd898509864be45428049012e079c2dd822b0ddd066e3cf819b0a671494109946910ae241a0cdc19b09862742276c5251e26248448f89390ea6490436180c909861fcc3f587ed0f3e1f7c43e8a850a6649ea178c9dd05be01f40728f2d0a4a0bc47898921123e1d4c92086c30fd61f7c276940c8a67093437544ed91b61494191814b028e14cc49f86bd02ba07cc48d854b126613b433987a68d7b149478985dc8a67236c2928f13028e40dc292814702ba059c48d42f1a7ae0524299419ba4821fb443e87530192052472688111b6d01f603e8913105625d40a58149058e035446b852502ba0b7c4d28213028e0ba481b407d8296052416380d505be01f40cd82eb117d066e16f807d05e2264a03ec2df0a4a1af40cd815d00fa236a35ec14b02920b1c06a82c90d7a20ac0aa852512b6246c4b588e3116e084c0a084bd1029066e0a3814b2092052416380d505921af40aa82df033601f4143824920a602fc7da407d8296052416380d502aa23ac48188ad0ea6050403e481590622044a01433d84260504a01419b8a4a3c4c49088db126e22c414584bd0496066a16fc14b029214dc40a88db05be0b24395833c85bf14dc40a85251046236c0ae814b028e247c16f82292091208e2938535283a14dc2e985611045205641b85270a6a507429b85d3102920de2938535283a14dc2e985250292242c49e820d2be120ae0a5814702920b2416387352c09205629281491029208e292814912e6246c40ac2112be120462dd804903cd15860a581470ac10cf629285390296149c0a38943005e0cf449f86670532193448d815d20a2091483447f785164dc44b747e3a6e2238a17ac2f5123e0bcc45d42f585b60b7445842df8fc60b7c17a891e8fc7250c16d898c8faf02ccb6a47d5adde0c3a3e9d511275e56b23e3c2d9123d1f063e088b105ae247a3e0c2d505da22ea3dcc14b028e0524096812f28211dfe49089a505c625e23a7c93d133e0b544c4474d8a72149c7024541987a1502376c145278d1b5e0a486d70db306e40e58f528daf0524a51407d8292078c0f085bb009201f2360d2ed0fda0cba34ec4bd18ed19d602e94688c97052443345dd828e40da29bc1491bee5074299c26503c514b62d2927282ab03840aa4525910e252a28dc5270a7219b2282c29f0cd106f60de85050826105c7f341bd881e06541af81bc8a0b46dc7f4842d2345140e68b83d31a5500de01b80788a03004c00c93ed2889018e10f858300c513ae186936889c7135408844cb845e0b3a02ac75700a913161859312893f0b2c16385b508bd018e0a283d30bbe018a24ac6130c365bca231d3791b0511766878a79097a341208dd3cd02363db21a8c5650a8e1172138c02304e10d3689d825d1f910d2e33d857c84e31dfc1ad4203a71e227cb4c891c83371d4ca00833082b30bac54740ef80261b5436c970c81d303bc07441558296052436d82ce81e7005436b89cb12fa2774a7d896080c7) (ReplayFast.packedGroup 6 0x5c7a369c0130da51d4600997248e9f004cb974125802604923a6c0132e791c9600996a48e3b004cb5f46ef80265ba2375c0132e191ba600993ee8dcf004c89546d7802650ba367c0131be91b2e0098dea8d7f004c73346bd802650d234fc01326a51a7600994e08cf3004c9fe467580265232338c01325a9194600993388c9b004c996464b80264fb2068c01301a11926009939a8c7f004c9b946338026229a2eec0131109176e00993048acf004c979456180261e0a2a7c0130d9514f6009927e8a6f004c93e45338026176a00cc013003114b6009853c89df06e47ac44ed8c7e12642064165828e14ec27680bf02c913b60a3853b017e3eca151c1470a7602fc0a582a3028e14ec05f814b02fe135c0b244e99272121c49244d7849243920b2c17f1f9d057e293853900fa199c33682830c8e149414e8db1017e059426b815d02be25d44ad874d12de56ac4b58155099e0c4402e973482cb36c4292821302ca256a26bc14b028e0a8e81982491f6505966d88525042600d40b287d71fb64f5c4cd8997133a0ee44c7415f92b601f416883130546057a265c4cb137a26d423e89b08997132c243847b1409132e50a847f13fd09ee29281eb0296051c297814904f209ec0968735059d03de0a483f0818f36ac1d9813e80df01bc0db80f7079a029403e85250296149c0a384cb26b21da41a780c70092040408380710b4a0d8c3128d7f13261d0c09f8961017a0aba268c7370c4d04ae095898082af04c40ab44cb8a4e14bc2cd806f036e03dc1e680a50b4a188a23cc14b028e2dca154c5230551018e14b806288e705946fe446985a21dca233c4f50c650ffe367947a87cf00946f141ff83fe07d21dcc47b08e50e7e783807c872f0364265433d8c7e1b9a191c08f0d3d036e06d96d085eb19e4b6e42f18ebe335a170cf130a490a3601c828c85bf0f3c1dc42d782864e02155c53916fd0aa62958ba884570a0cb5441f7ac8e5caa0fac5b308cd07ce0a58b5e83e311ec2a741ef8eae4cd20cdc2d314d902b60a080ac833314e400a9349040626b207bc06f014a031c03b81b70b4a03da091c5390a4e1ab433340f782925972063c06f036e02940a4852c80df01bc49480a500fa0c1c02e8301187a38dc2dd80c681e7149c1b140c780fa0b4429289dd132625f445589c30ea60a4436184ef0bc60cc43f987eb0fda20a43e194ff10fa50849b2941b0ace514c37485a7006612c432886490a1e1e8c4e8881f14220e7a037c0a500fa14e400a83cd00de031c02e8c3d13a2502c9848e930e9a042c1b2840b26aa271a063d3d7127101be494814b028e01bc2a580c712c214940a58147033101be052807d002201bc07b82a303360c1c091814501e5066e292814b028e246c0ccc15d045240ca07bc06f00fa0b44292819929321fbc3ec80c71266246c0ae80ab05164aba063c0f700f901be052807d05a2031c0cc814529321fcc428806f01ef0c044be406f89f2250c48f80f700de055425a89368333052c0a48123123e0ffc49040c7818e048c2b08920824701f41838992818f13e41e680a500fa0b44a4c875f0fda21f406384fb01ee0174b938c3d0b763934b2440c780fa0b44292814b028e11e4258892900ba3cc4ad98111017e09e2052c07d0a4a0c3405280c7032624a207bc14b028e152c49989390a72149c29a852f08fa048a063c14b292625f2052c14b292601f4186830b05a2149426b8469014a053449092f11259029603e82d10a4a26144ce89e50522506c3e287c30fc21fac063832f0e3a4f6203ec525029203dc0fa8199032642142928199014a01f4107930d132504ae29289ed133227c4403892e81ef03dc0a5814900fa4dec0cd891f014a4c34095419b833617e407b85250a4e14d40a482110baa57c20cdc0f70296052403e937b0332066c985874e833702940a5814900fa4dec5d0897d05aa264a0ccc0f7125104ae169892081ef19d405240c583823d3a052c12b014a092406240a580fa04ac052819901ed04ae0a5814900fa4dec09588bb014a1d9417a82d310fe22fa0ccc015244a028a095c12b014a01f43b2960c82cb14941098215133d04aea34892900fa406c095814b02924dec0fb89790f821b5a095d311014b066429b80a50296052403e937b025622fc16e8978825702940a5814900fa4dec09582d3117504ae17480a5814a25840fa8229018902964e880a502ca07d415480c4814b05942928147014a07bc0f89036814b23cc27485610296051c2a5819900fa1494191819b1326084c0a294990fde1fcc441812b014a09e414082830e5a1cd433f81f309621c5432389cb0f5a27620f9c52504264ee4b2889a68337192c03e419982ca052c0a4807d26f614940a3819b0456247c45889390192050c16b80c5206e0aac0f981f10452246c0cc930b12410b5e0a5814900fa4dec17a419989d21494191814b028e1d7ca4c87f30fd604ac0cc87a68457052c0a4807d26f60bd480d86d68337149403e930b1e25059603e930b0336052c0a4807d26f6149411589211e260592115c99300fa05240f185cd03ea08ac16b88c4845714940a49085042e27520fac14b029201f49bd897c8337052c0a4807d26f6066c11581f512f1066e0a4819b05c206dc16f901b0db10b7e0a4819b05c24212115d30b00f9066e0db814b029201f49bd82f50a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34bc25a8d26823b12c4278873f09e620a404085d5076a2a2451f8a8b08c2177c08e8a6304aa2a3408f821b1455047e2788a8908fa392208ec4f115121ce43988145043a0b9c40a92ab0b7611f4388865f1519039e258813309e606ec08888290dc211840738a3f15161ce42ea8731096220a42ef875b023e1c5416887110b7613cc54383eb0102139c39f811d102a298c17f8a59063e1b2412a88ed151904761f585d5010220a439f811d028a13fc53181ef151a095614f94e483df19cc16f8a6e823f13cc54383eb0baa020427386470cbe2a3423e8673104e298c07681ef287652c4247811f06e103b639888ae81cf12c409981bb02221b841f584f30baa0c1404084b701d6039c32f8d3f08fa3682073c4b1026606ec088882909e61b8425b8d3d0bbe2f5418280eb01da364c07384610baa1ce439887111b5216ec105881519660bfc12682551b16581c6c746e189e22f5c0a68b348bab13c427985bd8a32351c69d84bd151114663f08a8f096a2a1a182c4b1026606ec088882909e213cc27b830508c21462182c1bb1b020d1c2788bd7060a154c2ea85af10390c160ea8de0837713c40dd83051bc216f46da8bd68b7b0c1439c81bb0e6212c42de871109e613dc97a8dc910fa216c69e848d0dc2374243ec305068e12c427a84f31b1a02049458d5490b71ce439884b10e22191c6f084f509e613dc2628db517a62f3c5ea8bad07a612cc4138bd10cbe2f6a370c4f509e631fc6ea865f10b516f60dd83051bc213c427984f726624bec43385bd1a460f4c6e64305837612c427886e12bba0c1443e92fb049239f243ec6e12bba379c27984b103761b8418288672b9613c4998847b09f6222467347e1896e130c6a04305abba1ce439884f509e61c4438b8c7f1af20b4432f8d8d098a0c143f08de710b713d442d8d37090e337242dc47b08fa33923f0c4f109ea139c27984f71a662f5c68e8d3b1a86351465a8c91043a1d542ef8673063a0a4ca7c83308dc306ec27984f725ea12c439c873109e213d427386e110fa21fc6be8f0911221c4438b865f05a2223c6998bd71a3a34ec6a18d45038a123c3aa85df0ce6092470b885b1cd21f8415a90a51921223e43f84f309ee4bd444784fb1e05223e27984f725ea223a448c4f309ee4bd427892fb2662219c2de8d2307a6223e03b8efc90ff06ec370887d09e213cc27b848d1a7a34ec68d8bd507a621fc6a088898b7a01dc78a487f89e213cc69d84f51a6212c439c87310e22191c32f8d3f104e32cc2628a8701ce50ec14a8b3290fb12c439c87311e4621fc38886470cbe2224278825110fa2f5c27a84f717a62f3c5d68bd917b605141e9943a91131ce439884b10e2e1c442628d8d05fe57a41248e6e90ff13c427984f725f64cc443385bd1a460f4c03b8f0c90cf2f5425a8bdc8dc306ec279886710fe3c8c4448f2309621ce439887111e4a1b8421a8d2e911313cc43f88890866501c767488997a221f60e68e4490cf020427984f725ea12c439c84f11dfe10746938bd11a5234ac25a8d2f098a32bc10e8e40837713cc27b92f509ea06ec43c95b910ce0d9443e888510fe0974785488584ba3c9243fc48d083a349a43ec4f31b9237449568dc490f321ac6f2824b1b7121ae12e82491d01219e25881bb08a111861e98a8b096e34f2040c4f301020a9e15384c12bc10a9e54384b31505082e29885230ba906ee2eb85bb09e613dc97a84b10e861ce409e84f50266156438585d5022614a429885af1b1a0b34206930303760d1c1aa815b04160a9c7578e1701da219a153c2a70e7204cc1668461091a12dc70c886794b228fc0c98a4c854f1ce409982cd09e62a1c5ea8c8f186603b40c98e0e837712c4099811309e613dc97a857f03760a9c6e38ead1dce03b4a9a42a7896204cc089882907620a9a414c4f109e613dc68d8d1d096e2a02153c4f109ee146425881330226118415383ea88c313c42798d3b151212340768eb0854f15fc27884f7054e0f8c78642a789e613dc24684591a7a2a1c68d85df01ce4b720ddc73902660b34258811309e2139c27b8d7d1b923abc70b8eff1dc603b41da8a59151228fc5408a8b08c20a9c3ad81bb07a6177c94b408189e22a2427880811a510fae1f583b48fb723349f988290fb52166241936a90af0a7433f816727a61ae242ac763288d1f4e14b85830fa521466d5817f1d710b6616c94bc9093567c76448458aaa1ab45a948418a4a052c0a38841108a07b482f824b208d1f8e0a581470fc521160a58149212e092c854484385423154420483b8296051c41d4841829643f412590d689d313a449f483d8e42028445c47ed897a1fb241dd033049641122a0c5a50a8120e67e9824b1f7d20de1c18f9e906301f418684a4905704c4b6c48238ab2248a40fc5550cd9205610e93c690231af408845b7808a16dc0d847f782b64d442b883548feb0b3c09f81fb02e91fbe02b85368fdb032c99488432c311f9629785270b351f661ff80e28f8f0afc18947c58e621cbc0ad8dab027e02c429b8e7902f11ace39e872f0d651f0e23a92aa822f0c3408b47c18ae216623dfc57329f91eb61fd863901291e8e14988892a01004e0098ac68f43004cb5846578026195a3c1c01326fd009e00980268f03004ca31425b8026096a28bc0130a2d1dfe009971a8cc3004c33047738026) (ReplayFast.packedGroup 6 0x4e41aa8555018204241418081000e1d1c39c81390e6204cc39f82df08923464b0f827d04fe18e4a488aa50fee14b442b81a705990426141873125a60a0c0848291052a1cfc39886b5056613c427a8ccb19a211ec6544109860a061418e80870102001c63a810905061cc427a8253049e3c943728ec102160acc22c80a3081e111c76f8551004a0e0c1ad87ff107e122414992d316210c7612082531d010c1627a84f705061cfc09c831d04fe0dfc13e86390102001c127831f060a1124060431f8102001c54c84f50e1a3ad47568eb108b22cc218ec28302720c2e16f80c082130424141813901810c16398873f0cd2207c35c418584a2094c6f2410985061cfc09c815b04fe0b7c15982830e7e04e40ad827f05be09040c28108843b111c05141858102001c129824f1d023b04043947102160ad4713818501460204003840f088e3b7c6e18383043a3bea0c2c1b91cb10426141873f0272056c13f82df048202040038c75012e0014004869504a636a47928e810212021c051823b081e57442958edf26060e440c28efb10c24cda16fc2830102001c9368d1910650ace1298f34852f0a5c6de824f1b810a5e12882571d09095622c81cf1016380a10ec4f509ee5cea100cd7b09ea13dc1bc8ec483df3c8c77b81cf88b21df20ddc5af0e16076c2e9414589e613d443c95b9110a3742090c3790af904662c085851465044e0bf800481db0a5caa540e788fe3562067cda103963922064c14508fa19cc3d14081896204cc06480ed019e5cfc04040cf896203b4089873902661eeca4080e7019e13c427983eb08fa18aa073c4f3019e039c06481130e7203b439884b10e2e1734414846109ee13c41f18f0e81cf039c07684b102665202073c4f309ee1ce407687310962044c38b95b10e2a56f41b280e71e361e4c768411381da033c258813309e61464a4081ce81db033c06484f3022603b41808307061a06ec0e795cb028a04646a08c8f29f6319c09c80a1053a030208cc0c901da0c340e7813902320a0ca154119819e12d406480ed061a0b4427983070376572c0a2875f06023254364811918d6044c19987eb0fbe42941139358823319dc142822902420cca076c11305a2033c06484b10e861ce409e873109e620a404085d50612197c0768711028a16ec2e681db08c24a2408c84b7151629342ef8217278d046669e8a8725d230ca089c2d1019e032427884f30226175418480ed0c56033c0a283eb0baa20a406487430e6213cc23e8673052641bcad1857f079a11842e6861e82270b4406780c9027a13cc183830d0376572c100847d0526568c1e6933e819f032425880cf02260c340e7813300ba1c82089c0cf09e2046465a81ef19220b4c08984f31a7612c409984f7022a3ac497a821c819f13c40f78c91023232d408984f31a76032425887430e7204f439884f701021754544814104aa033c6a2865f0e2217340ed8d43251230d410b95b10566123472240cf85a60c7427a84f11a6619cc14987591902033c3f542b39c8209542788119196a03242e6870b03be076c6a18f0b1b36385c10f903084ab13c408c8cb503de3244169811309e634ec25887390e6213dc7588717091a56c475741ef89e2046465a811309e634ec064813303de17545448303268a0ba4af68eb1043b123475741ef819212c409983012e7d044e2788113196a04660648731067e535c18485d4822713c42798d3b2bba07bc64886c909ea34cc06484b1027204cc39f831d02260b4c10e8d450ce61d6406787eb12320ccc544811918d2017413e80bf0221033e27884f31a76033c36484f71a3a04f427387df0f4e0acc2ef85e30322350c9be8c34843b577408984f103de324425887390e6213d4279821d1a8e095438a87bb18fd095627880c92bba07bc6488113043a351c16984f71a3a12c43a18739027a1cc439f830d01022a2432f81410e2216ec2e681db1a864a242ef875d230230d43f896df042e21cc2bf8606843b13c42798d3b09ea34cc1d3935918d107be064873902660b2c18183010ba9044e09c84f10e7e0a0c13e828518d1032606486e081db454453140e79e06123478d40c989e603240f784b301cd032607684b1026602840898721019208743a1873100ee189c312928b27950876279814309e605344334201a98e35320ddccb3096a32ea0a1cb3b096a2cca076c0ed147e0534515411d88f6512a076c4f3096e039e5ea814d1665032639f84f301ce025c08e80e5105202042ea86e108c20fac25b81431a7a2f542ef82f3037632cc12a80c91a7e00242bf80ed03ad06ee39f84f3043a4aac9d9847d0afe5b7c69f40c982861cfc27982551a7e11f4afb884b25da03c40648c8f05fe3ad208ec0e7023a06ec05081cf89e213cc08f8d3b1a8e12e469441bb823a06ec07384f7039e028416f85bb040212cc5e88d2b1a2e140c657821d0bbe0b9c376420189e62f546938cb305ce080216fc0e7014212c40dd81cf0e721cc438b82d103de080627a84f309ee12cc6988d3d1a362f54659821d07a61f0a0f7cbd1029a2cba0e7c4f11a8632d42788bd7043a13cc69d84f51a660284add82011a5106ee07384b10e721cc427884f3039e34ec0508d29097206ec6a341cf81ce12c439c873109e6028408f81bb898a0c2c0e7820b0e2a1564335411f823e12fc2598d40823f)) (q (ReplayFast.packedGroup 6 0x44a015c32b065200ac6d544318eaa0a3c2c1945b25421a6220dc4a30836407c21890008837106420d90088947329481544958da20bfc38a43b58ae24d7c30b864d0a5a1a0c099427580ea02c414e935902261b2c05a82750d7a038e02080e285fb17ac3b88325283a4a0c033938b05fa044c1a995af2e8a147c29481cf0df2176217ed3bb250650742f58771064a0aec02083b519d606cc9cf86a72e0d0b9636182e528d5035606a82fd021d12465de95f519c5123e0fe8df2891b02c42468d2081731a2405c95fb188e006434e80dd022512361928067278a044c020808f00311226b96837a800b00143fa4461800a1efa222c005092910fe0029704882f001469a43ef800a16a21f6c00509450fae0028600876b00146424275800a09d21d9c0050f290dfe00283ec86e70014ba0436d800a0db21b8c00507dd02d600280b486df0014ad34355800a5bf21a9c0052b890d26002859e868f001431d4333800a5bca18fc0052e250c760028eca8617001495c4305800a229216fc0051d750ace00286ba852f001431e4227800a52aa10ec0050ce10236002808c84030014a0f41ef800a1b320e7c00526a106ee00292de834f001497f4185800a176a0a2c005254d04fe00292b4827b00144344139800a4aea041c005010504ce00287488227001409f4109830a2d3a056c14105d21b0405640cf800a18eca3640cb8dde1ad2040c52b0a461662015cc5f02ba30b2010c47b1ab5002606586e2800f14ac33540058012001c00280bf1ba9001604080070266001400484f7027221e40a28de5068e1054acc959d1b8e36b40158569019e114c6e28021004a0dcc1ab40cfa5160d1a040c009017e001c6ea800509ee05141a384592b32371a003c133000a13dc04b8885019e001cacc928b08a6020422c825d1df502060028133110a105c27a8cef004313d42788d5909ee353c0d382d10012042404083cf090e4edc6ad829f1985001e00287310e7e1ac40038021019f001412e8f34804313c427a8b20800f001443581a700121d1c09e8113087e0eca002c2b306aa00140bf82970102001c54c8021019e0c746cb8ecf1da206ec28f855926063b6c76292db101a073a0ddc021044e0c7473282971b2e069c040800705660014067835502fe151c1b7870d16a61a342c788650f62369471c40cf8102001ca96820080430acc0028353004235ec1c8879a80430acc1aa800502fe0a5c10e8081000e2a640108f1b0842033c6e1402186a60acc1aa800502fe151c1b78297043a00840d38081000e1c3454c8a9706b6370c3fc88030ff620143d8877b06a2163434685f90376529c5a9851f260607bc0ea8d9d039e36620ddc2b306aa00140bf8297034e089c6c592db038639f4705855903750ace0d38081000e1c341858008852f0c140d3421d834e0204003870d1a3200241138347108a36e20d3c009043a069c12b8874834f0a5c0d3821d06aa00140bf81331d620acc75a8ebf082e0c7475583911b86073471a4297843a069c04080070e120b7c24882570c720a5cac284451d550b7e04080072bc60d1a14bc025034e020400387090ab208741aa800502fe151c1b78133044e398475882b31d6a2d4c21083910d1a51341ad421d843a0c7c0d38081000e0b7c14b8445081e13dcacc81330042095c7588ead1d560e0c0e7855113290c7e00482df0922567454a42df834e02040038297088a112420784f72b32002409982271baa371c6e88db91b8a0e0c012855106b61fe440281cf2b3a36b214bc1a70aaa002435682272922124405f8db8843b069c0408007043a112475a82571ba908762aa80090d5a089ca488e72834f069c7608257027237920d3c25904ba0aca09cc0bf001104ce040800707ca2a6463a8144801304240d38ea70012096474240098212069c75382271cba0204003825d1b7a021c0858009043a3a22004c109004a0a5c36f831f1c1a0b7c75185a31c5e06e4004813d027204cc27b8e992b32495c74642df8212020400381a71d4e09746de810b05bd0c7e08481a71d4e09746de82271cba0ad4550852b0e7e04e4a38827f0102001c08580870e861cc4969830f0d3e05d2004c009052f04240d38ea709e6020400384f104ba21b46de40098212069c75380050a860dbc27984f5044e3974adc8e970c5a0d24040800709ee1b7c3878ea3052e3a2420f825d0012363c27e92f50caa3a3c6b3887a852f042414b81a71d4e09740408007274a36f214bc1a702123a9c1138e5d0102001c14b870f0abe09746de80870216087214bc109034e3a9c040800709e213cc12e8dbd0216137c16f84470abd069e08482271cba0204003813909ea1cfc27b8639034e00141aa815b04fe49b411c82970e1a0ad40bf8e0d063e147c2ae855906ee3a247518e8d038a0e14ad0431f8e621cfcaa341a7827203042aa8109044e397431c814b0102001c3a3873902721cc4099873f1a3249b4552844904fe0b34a48866d0fee195c0d38856844f0914124822684ab0e2c12a431d810254b400343058102001c38684f109e604342704227844e0424040800705660c146de834710f21c34185c6ad0aaa220433343058102001c68c8109017e092c75342df8102001c27884f31ac10ace6e08109017e3a120c2cb5916cd0426084828302721cfc0c2815b04fe0c2a0c2c1090506) (q (ReplayFast.packedGroup 6 0x22c9af82cb0e56189a138c42d04e10d46b85869684db20241ec42018aa616bc2ca41fd89f610941eb87fd06ad05ae13681b702d6019c100938b04120726054846482d707340e481fd03963e4c13681eb036e47cc0c4820128be419c033820901520ab4346816b0f6621741a8835b101505ae0b58e5123b50d6e1c78ba4840307340e481b903fa42dc13681cb1f2607ec195821d1ff61164128919c83fb09b403e81b70e7e16bc0fe85eb06b61e1c23885530c2e0ed4951812f04010ed630c85530f0e17ac2d7832b00fa0ed2238c35b00ee11c22eec5590fe21762238c26d03fa4e2c0fe826d0bd6189c39f835b0f0e01f40db81fb0db211c228ed19f04ba3f92238c03900fa006406c87c486b709b40fe938b04da07f439f85af065601f40db835b0aa615c429685d90bba04fc341935e883f185c2a985af0ae214b414b935f26b2166a1adc1fd0bf21cfc2d781cb039209b4195807d036e3e440c487f52e1e3e1c28e85c90fe20d6c1c283631f090d6e7ca85472ad2218c40083631f0a00941ad8253083e3dd47bc84711f1914762ec85590a3a3de43e1826b1ee91fd60e481cb1f1609b40fe89271f22151c0c4873f0b5e06dc01a94a51f0e55ac1c4885d10c6201440085d9253a156c7c487f71f091fc62e48763088a1bc43f8451d8bb215641298f9483fb1cfc2d7826d036e019c0fe851c8b2b16542e941fd8fea1cfc13681fd00720cac03e81b70e4a14dc20b481580ce4b9439280d909e51fd639f85af036e5a543fa4595865607f42b885948feb07240e58f910392072c01a8f870fea4c2c40a95ea8a3b147410446df8dbe47922cac595101b1bbc0c247c38a4615647ca8f7504ba19bc7a2473f84da4eec13681b7196e14749e24201840214b42b682b30bb11b6628f85290a56004c52142f985f232aa2a2c54527c5127e39f849e8c0702f4089426d8f8606dc0e481b9039a072c136860304da1f0c0db85530db25074985833f2d5a1abc2ca46d9839209b436c902d0372574c8558c212c5618644068f208db307240db86d9293a00f44144603a16e3af47c9960108be14a429085b5034e166a136c60300ee072c0e681c90f8606dc6c886d91f2652742d7800f007a01040d7881d283a4c2c19f81130ba61cac29182cb04da08ea40ec1c903963e440e481cd039620747c946039066180c41981cd039206dc41f85b7205a580422f91e323e6188cb9685292bce0e241bd91da907f07340dc81c9216e3c8485a95d321560e3cb154833839607340e481b70db23e4ca4e803d00f1209e0ba857905665562301c1cd039206dc01a941d00e20cfc39783c90c0616dc81681ad23be478c8ed8b75076249745a14603839a06e40e490b71e4242d485695490c06062485783b11685202e1b191d08f87073419d81b7101616dc0e487c3104e40b4b00845f00ee477cb96852923c60dec8ed83b1093d209e0e581cd0676202c0e481b71f26527401e8827105314546104827839a07240e58f9306763e4440ec0352c563e1c40ac3852ba63e1224fd661161906b622f80390a52127c0d6480d871a42ca405c33b184207240dc81cd216e202c30c8f212c56574c8558381006a42b2405c1cd039206e485b86d9067642d4b1595d321560e3c03b90b08fff073c0bc47f78a8a0ec442f83588feb06dc2eb47f1839e14b23f5d5a50d6e1564377449f80fa00640bc80d9045e127a3f0c08700311f7e5658b0d03e22c423e1c187037207340e5909f233a40b47bc47bf8bbe4eca3ddc537018117f67d385fd22711ec63a784aa8f4f1be416f47a3a86217523cdcf6903a244123cac13b00f11e4ea6492830b391df6396873d0c491b8e37183d48ebf079415d81e88a9309742a44755a112449a3a4d05702f643b22d0c53f0b411d1e876838721e91d0e55c8abd07722ab22d0d4bf21f5065e2d0819681971984065473983621ce4b83473f8432083460c4739a93a06c4363852908961662398d0f502f6416a38bd0f102f64162376cb8522651b96864965c89df4fa402484ef03864232371cc9d0c16084c10f8c2f0dc30f3c61d46df84ba3fca369c25d23dd1b3691f825d20291b2614b823a8d873c5c1258e6a8d830f44548418f851605740c746bb97f62f345f38b87180e0ee45cc46b98da6033a077c32701de04ca34ccfcb04924382338c1d30cab07447d7464d864a1dc416f42bf857e044a31ec6cb019d18ee0998711064e0c4a316cd9504ba09248c5462b97962f345e18bab01922f1a30fc61f21d2095c7e0461f849e090486c4601849209448af45db80f23cc404a869c8bab2bc45e58bc308fa2f1a2d4d07502f645122d1c0dd0b3f036400c458f94b62e742438a5c8ad3388c1c38e248a874f4cb7693768a2f47dc900450381ae145a27fce512c2113f6ae9928b0c4513de1ef92a489eb1af4089806500e219e408844f3865202c408944f1801e037c95984ae89cf3bcc16444c980ce044a0c7c18f2d264a121eac4c907aa2c94b958c0e87ab0f541e8972b168113265938b65079e5cac5a144c58ea2312a25cc1a501ba503c94444b5856a4ada259c7650991128e05980c088e3024c3218e7e88b309248b6826b263a476c97285790a5605c49af91f31d7a0924128916d233a222c11c87971cfe11c48f380d923da116408981fb03c642dc88681b903122af207dc31d01f6) (ReplayFast.packedGroup 6 0x1dfa419ccb72d291e9e19593c5051a069a10cc3ef2d2908063d38596839b2c7c59e83cf169505869bb94d8816b017c3c9805f02d606dc0b0832b016a4eec9c581cd0f8615c442f40b580ce16740e482091cf21c942b880b525c90736033832b27764e2c2f585710b82044c419876300ee18920c6c0670aa632dcb2c8209278a4ddc14688610401058602f804902d64a2c0e68161184206dc0b5805f05c24a2c43481cd2b2e40b42a986110319083e1078219181921ae30886170c32108c9c286d50ada36ac6d7850f02f650c45a2800c90d3015c0868107105614dc27a41cd80be4f4c03b81cc841f2b541078b10839b58ac61081b7039a1da49eb862509ee58bcb00877f893e0f3c86441cd984206dc02f82ad2e0e189422f872d039a1b867b68c548d0f0c3c19386868dab154cb83859b0f4e176235cc5550666199a324d0c724e11816199834708a515be15d928d0d150f5e35c813284631cf439786b484371dfc6bf808c837315bcb7c413d864e04cc09e86d4831b363434340a9837222141c084ee80bf02a41188077031a59ec6109301015201dc01a8071036e08c40c6967b184236c415683250422017c05e83490226006406c9513219205341ea405f81520634b3d82110462308419281cb00ee00d403881b71b620ab41e492d31a261cac02f420d8a6e0f5a0e5c0710d7a015c20b418d815201dc118818d18424c040548077006a01c40db8231031a30846d882ad079240b4ae995f3039634520c6c0a900ee00d40db8fdb27ae06346d882ad2809072e1ea821b041a1b84622418d8152574c118902d006a58e2054c23102d606dc0e592711f6202a461095f3064a52dc1c98fa700ea063405e853f8d2a0eca0c6c1cb296e08c40548c211b6257cc7d880350a7e4b4c1a0818d0e5a5a0a054c1cb046206dc054962b10d25d12054c1cb0462188ca5b83e1015218843b497450c0a58b2054c035036e02a443541cb8462072caf981b70462072cb158db1055a0c9401a816b27ae1dc494180bd114a21fc1f888ef16422ca4b7c835511161924a4441cb806a072a452d49d0f865484032811291471bbc35848898ec62224099489fa37a0e3c8d240478bb2563c2d680468acf015c2d2856691330fbc2e942bd8b6a0af244bc03b0ee614cc046846e906b022c36447f78db657920e5d5d30fed06e60dc81cb1ead07360e681b9214d129e2ac8cad0ba5017e0db823102d6017c41a80392cf2129c46e48958692017a108c5250422083448548918666522243fc18910fd223e29a85270ba5222e43f8f610d1e0fc2444c46106fa1a0432448858372072c7aa42bd857a06ba43fc1b903963d7243ecdb1165121ee24390d090f32074069837a8d0f0c6418786870b861a0c15944d18e56134241ac87904365192253d59700be0c5c1a49263059d118e22b84a7040620d2084c463021121e659b821115b6288456b92fd15b921ce1878d8d04765bba41fc5370535123637d883e853701cc0894231891a06dc14d848d03d614940b581b7278a509c397873701520ab411881ba90d336c4156429ba78a509c15685f305364b92433c5eb03d6149419585c30ec6172437c88638d0604ca118c65105ea0c4411884e6891b07ac29281b710d236c4156848d036e21a46d882ad10c60cac0b580671016082497285291be206cc7d8804109924a34a5b80bd0682219a434c86910e64e2a43ac3190d7a13ca439c1fb10d2218c9cf876302d606dc405831084472c845848b2b04462c92436cb092b462c92434c1eb0a4a05ac0db806710d2202caf5887310da13cc35e830e90e706dc033832b02d656441048dbb099221c605e95c890db00d4972851f10d70d8c3fb4869836e07ac292816b007221a46c6801890d307ac29281010d21219e590818d0a7d218e0b588630e0a1be40db87c310ce17240f585250b5e0cac2f581330d060cac182938a90cf563428f80a900ce082427992e490cb07ac292832b02660824341857925c9218e0db886305fa175a431c1b702d61f0c18881a50bae55640f585250656019c9c581130a7a4b92430c5eb03d6149419587690dde04ca42ec1eb0a4a0cac2f585c910ba081242fc5c10991217609981cf0d064b92219c433083510de20d843726c51b5636a852c90b721c4342852c906f38741db83910c591fde3fb81cb106e3e5c1c58f9a906f0e4441b483594e633f467b8cf3106a33c242bd3c50e5e4b4a359c6570d65212e0469348907f1c1c09948338576040418a4829868e025240ec46106f51a1e18783190e0a1b24b7746838d0e1a0c296480b83d6149419581a50576105a404c6f5026517be0f585250be617bc330945c90031d840f585250d4a0dcc32b47fd8d4a1aac09947f783963e623fac08d08a91fc609982cf052e1a2a3e2c2bb061d1f0e15d87b3808233aa34ac2bb02251a4e37c870502651a461958537099113ee27d869123ea1a4c8f546918d221a548f7473f8e661d1431046d98db2473c1c591c48db30e0c1c891d88d1b49648f484331fed17ee2fd969123c20e148ea459599e635c453944fba33e466c347919688e30fbc1f585d888b315e46ab427782b636ac14b827707de14b220bc53702250f5e06c8112876b5c1c0d942f9876a0be453043b585de0bb453f435b962e11f458843578bd639e4392832b00fa1e1c20b80d90a7a)))) (q (q (ReplayFast.packedGroup 6 0x2f408983b30082167a0fac6711f1d071635e85a3062900ee021874f075900960fa81c5007600942f485b0804b009402f844a838b097c0e2826d051a3f6c01285930ed207d402f80050a864a2c84a91272236410c312838100662f7c897428d80be0094b768593036e07d401c873884db071402f80052271071602f8025038a1da4952959884bf1ea4acc41c5838a3f6c01285930ed206dc0fa805f000a17e42a1928b0c4a5bb4b008755205e1b94146838104be2f7c845425f9abe0ec41364025a5160092019c5a700660ec4ab38d5e804b117c9dd93d3004a097c00287e51102017c423863f0aaa45543b892d3000a02fc12e8fd084bf097c22f81b703ea0bf43f281cb07b302f444a425f88be205402f825f0dc2595c312873d1ed900962fc81f52e0e1f9440a845f277621a40e2800500e24f4c17e902f051a009498387f90ff6201441683d9075e56643aa8d5f211600ec3d083ac90d3117c02f86e4902b117c02f86e525160a341c68952851b001414646e184be4eec9e9872d0dc1117eb8381b703ea00e422f8df10bd64e2c2b8881490c3057462c485f84b61bac41fc3330d6920ce29b801901060302415cb1b19360a2c0b38c588cab19548f6482983a23e020e9c1d303aa3de20fac05f036e56cc939851510521da4b7681f50c4920a60db805f24e61e54ad98f310992201eb8386c7a18e01e202fc07700bd16fe58492ab16490af658483351649017e93985bf00be1da40db82bd00724e7c3638620857b14542df805f057a1da40db939f0c421794a6593588b7f16fc03b92728b7f0af402f87690c2a0c7c2c98591065205242da852d052e4d6215ec077057a49ca2d0cb09050a2b8a20bc00516122c9458e8acd05ce4bc215ec14900be1da40db80270a2a4b949c582bd0c4221c40fa42bd80be1da40a4802725ca4e2c0db8515057a1b1403a83df07c20f3430a928b0b2605140d381330dde4a0c2d0867d0b7e2c6c20b8005036e0c441878c8302161364b318291193d16fea5b86c50a2a16fc0a487ff100e105e15d81ab082d201e00281b706220c3c641810b09b212c4b318807187e33141578c6e900f11ec9dc8cc2857b520cb7f82bc8fff2b9459a8b2d159e0ee459846c5800a36140ea8e528adf0af4099856f0d891e2e6708ce714de130c3bbcce12772326a362c1af076614c4059868a89db015c080883e851b0a3488d42fd800a381c0e28e52840b13b422941ef8ada1a2a0d9c041036606c406c85eb0e49017e03a80770a2a49cc02f83270576044c0f78771017a4b4a0f7c113017a13cc62a85a080bf01dc939851500ea06dc02f94eb0e7e0814188877703dd08160db82fd0d8a5d1202fd70700be06bc19582050f16044a177c4d908ad0b8e1778cab05c631ea177c2ef05aa322a2b3c0052c450d5e0388fdb0f520df42b393b0835b0d5c0d641c1800a070470347dd800a0704846475180e23f6c3d48751112e542a3cdc005036e13f4aac837b2c211db6002879a818b1db40e8800501891e9e00281d11ede0e4c7b5477fa28e0e3c88a47519fb61ea4a8585ad0ea105e60db952102f11db600294a28c93001487481d11ec518a62e185c90a9e218a28ac0050b7e3d940ea910c893f1be42d585d888db1c2c2e1846d2c46269a236c7690b92228a22ed4eb2b490ed632b945c86a70c3c4398327052e5bba196ccdf184e338464d8807190d0ab628c845c851b0014b09425f800a0cb20bcc0051c0e070c6c240d382b636ac0bc80d30ffd08d61c99118843309f4100872d0e7a49e2064ccdd19ce326c67280c919c108466948893195d07be0d781ef06210806341827c83931a0c9f5416b8aa61762054c2971051017e0209574800b017c0b581b7015200140e4820110663082100c32529921db435382188393154c3ee93670e0a36ec1928200800b097c033832b000a017c0db9271046a02a410881c9041215c4972827500f1097e002805f036e49c411a80a902d6308415e8325299207240d342358152167402f40a9800a017c05480670a2a017c054938b0ae24eec443832b046a5bb413a92e4846b017c054938b0ae24eec033832b02d606dc2e097070992202c05ac041036502a6002805f02d606dc05a86192b6600d494582351b622294054962a846b001402f80b50c3206dc3ca86170daa05aa107c3f708d902d600280b51b624f5cb17962b006a1f5c107847b296d02d6002805f02d606dc1569707110202d430e807524e20af40d782bb064e04cc16f928d09e61a2a05ac005036e192403c400580be00146d880b50b39080610087dc821b14b411a869c816b043402f80b5000a06dc6d8816b0672063619286d4821b06dc0028db1055a01dc4234005816a06dc02f816b021a308400281c90f4d001619582ad04be36ec9e28df10ae218a414682bb056a0012086c1b705c202d402f816b021a0ed40c68352876b184430b855305c2164435380ef2ba60c44187870f030a041c4154353821a017c0b581b710d658aa086c0b500be05ac0db810d0656019c9dd85eb06a600e43d382bb076904360db82e1016a017c0b5877f0ed24f5c353962b09ee58bc24f83cf10be03bca89810d061d217e02f81b70c2a5804864477f836e017c156962d080e58bcb83962b08be21ea086c1b705c2015c29b816b0202041c086805f251658ac415829b1c02) (q (ReplayFast.packedGroup 6 0x186400281b72ab217649c285ab07de0c7c0d3867d27ae112a0d6c07105f1062e01893bb27a6007401295250c32004c0028e3121fe44140c98fdb220255241c0818a832700942a9801d002601f43a89598831742148829037220200cc8814151806205440e0801d004a01dc2688013283a06dcaac93e505c60d5c3cd4151803a009401895d30026001484993bb00ee134488290ff071e06fc026c005210a06dcb448acd03264f9457b4031803a01dc0098025036e40b40d6938a803b009400980c50b5e05e403e81b700621d8c2e4804d006200942e48763003a004c06285af02f2507400281b7083e184c03a81b102a2062c3688865104d062eae987630b5e502442e86f72c4604545ce415180260314012817900621d8c20f81b100ea184cae985c90b5e507403e8005036e4e2c40c82b32c461bbc341825f2cae1922018c025002603142d7817900fa06dc01886190aa60542018c01d004a004c0628179283a001401895d30362588cb64403180261db400e941d0f4e5b2200ec025002603142d7817900fa06dc01887630b920074026c619009900760028013004a00c4ae990ff0ec63d9400e80c50b5e05e4a0e807d036e17e4885841f079a0f840d891010ac60e142a28c9b0eee3384b44818b2b4612c421285dd0c92336c38a80bf1a3d06c603a83df004a16bc0db970f03620de220fc0250b5e06dc10386c682a3185c026c611083e4e2c40c80a5100d00c600980051eca007401280c50b5e50740db85f90bb215642ad8553221e43fc88581510eda0f7c1f092c3253a44048818563070a00c42a28c9b0f1633840c595a301ca1a3c0264151800a442c1c7814d1635045603e86bd0229053e3a784a8809b053c0a88f4110061fec3c8877b009a16247c842ed85aa0bb452c414382862cd217cc2f905c61fbc11344098812080a12fd52104bd199e6c48d7e81bf037c06e86dc8b630ca429e80190226023c14045a78e9e5ca22b7c00f2b15145e15188fa89db56cc2ed40d38c72176a009c013069e034a236d03f226a4244896803322450b666558cc118ae33341dc8c24808f0dd47ed4013804a06dc23685a5008e004cae984ed0092145a02fcafd16962c3c16c8b50808f034c0db802508da017c00981790b4a01d40e28113017a14dc35b8559008d004e02f80d3036e009423684930b4a1da4009456788ae114c082849b09c1004e44e9635002511b6236805f01a600943858def00ee2272236c0250e16034c02f846d113a37ba236c0252ba6034c3b4805f000a06dc1ef817910f211b228bcd511afd13b62768318854f0a9c69d8d2909762a2224fc4b719c106fe01281b71cbe05d40df862688b70ccc33243898a2e116c52991f90712484222dd69d070e1ca21f8cb1b10c2309a1cec5c90b8622241aa820f0a590e661aa96f90a59083e342857c816f02dc107431589c2116c26d41cd8bd6397a0e1c6e70032023435f40d380be009400281b701a601dc038959709e613f40e185a52ab24b940e687450bd213fc301928d03964a0c29d93d72cae088a0e6c0d300e206dc03b959709e6009427e81c32ab24b9402f80050c4e1ccc089860306ae0c5429d96231635070e03884f300be01dc2688025000a1c2c3b1870f0c4e06ec28787450bd2180c185853b09de598c22b81cc81a7017c0128005036e034c39e85e70bd617a43098e5f2b660ff427e88a52c22339458d853b167e33749eb83f108fa3382069c1b7004a017c06986270ec655643b795b31e6222740bc84c91c6e05d4452879b19ca2c6c670853b167e310c1f840d3804a05e402f8005036e0f7c1f0861b2ba601d443c80d30a3e148c29385c90ab2588c0d781c325ca4e2c2b783f119fa2c8429d80bf017a115c08986cb0739070e4128874835f39ec946808d2bf20062069c1b7004a0f7c0bc861b10f201d4ae983e1000a070c06985d90b4a563c29885ad0dae044c36586bd038a138496980bf0cce159a069c02502f2186cae98075036e0f7c43c849f0266070c2e18865134e1a0c069802500be05e41ef83e100ea170c0d7870f0e16574c30d800507324b4c05f856788ae105eb318cda8733595c1508398835f06dc0c881af04be0bfc29d84168387017c2b340a58dde03ba02fc0a50386017c01295d30092164430886170aa6186400281b7093e176418f8cb70b5a36c4b5d935f0f5235441bd8d7f0fae069c22584ef171215366138b1b055e3162277cfc904a243c2225c44b0ffd117e88f9113070644ca225c353075a24143a34353a07605f487840a58386017c01286110c2e06dc37c844b2b2e0c7c0528db106a5029601285c300be574c02485910c22154c00281071afe203405288f28387117c01286190f2a017c30886170aa606dc24f958f09fa069c18f84ef03864a0c1cc935f07e20e34415445f804a18643ca805f0b2218442a985c3101a13f40a480f7038613bc1c689a680bf017c01281b70aa65c1c2ec418d864e044a02fc0250c2e06dc0c6802500be012430b81b708be041c9458d7f0da9117e0db805f0896009430895970aa6406c6c6868688970094816886707634d7c9c541c3800a3d9c0e19086875b0e341c3911080bf009430c87950c2e06dc36a402580be0094311437780fa195c389431581660dda146c083011a114a0d8c1b104db010494641d1abae07442a6425f8292) (ReplayFast.packedGroup 6 0x1c744068185028a170c5b885e325161df438980751066083429f8113008616e2106c0bb106a062e7118383076d01be0b585910b2636c400e86a70566061403e82e100de0c3a0b5c01d0ec6004c0c581472a060734313862100ee17242e185dd041a05ac941839d056604cc1f586f9022a2f6c5d68a3f2b8213ea1cec1470e6a1a0c0dd43698baa1e8c18fc73510b505ae00e87630316051c0e686210b92170c31395030bba08341e683c700260a0c22c80bd026605ac2a7882502de1922106c6ef1bdd062e00e876300264e2c29d8283017a02fc0c593d72d2e064c2ea84e9063e189c10683cd064a192218fc73d07fa1e8a106c7630c420e74ae98d1e831736c40b3938b003a1d8c00980bf2d2e0c7c310820d2ba61d046d580011bde5b7c5c88709031610b46eb431f8bca179c0288588841b1d8c00986270c420f7c2e485c32ba6011c49296cd05c24492023c6ef11461bc4099401d803a0c7c02393d32e0e4d7c9dd8067036613ca077c29505222ee2023c31f002600740e683c72a0603bc0238ec90baa3f6c1b44047803a07341e3950301de0c7c023928300264b9410685790f460f8487a431f803a0734a818769089616449e9935f0b824eec264831f0b6a06ca225c769003a540c0a386270c425564972817504ea4eea023c01d017a05ac14e80bd003a540c22593d32e0e011a225c01d017a05ac41293d708b2540c0a3801301de1e8c225807502261af423b444b8026007405e816b27ae209422c950301de50c431584fd071103beb85857b01dd05aea8192e502e214a4023d3bb0366132200ec01327160074023928b11021f940b5873d0bce01442f483fd0c2a18fc2aa81af25063db41cf82ae835f004c05f8b3f27ae17547e5825d229505ae00e80472e0e06bc0b58406875b05ec7164323a51613fc1c081c582f641520d7c047003a07140fc95990026178c3d18741008e00740e281f92b321f9400981930baa06bc05b80b3217639ec34e80190182110c08980dd2941071600e80472e0e1f94440938b002602fc0fc9599036207143b8941d05321ae40d7862d0f2e08e419194cb06ae39ec32687f086af0ae411c41af8026064c2ea80b70d3a06ba0e2c013003a011c0fc959905064a2c9c58357089618ac0e283ac8897004c0fc80bd050606e459f9385038a1df21d6c39f0dda19c41e7962086af004c00e804703f256642ea8ec9054107e63f280690f523f6c1ef8e372a164d743968733112d011e00e8013008e1cf42f385e90a762cfcb4b93d70ba9011e29d83c7003a004c0fc80470ee25074b6994052e8a01d4b4b85a510f206bc2ea41f9878e004c3a087330e7e003431385d507be556459f41c5879a1922023c3c7003a004cb4b81930baa011c0e28b3f0d120a820e2d697017a14bc342820f08de00d41fb869d0032044c06e81c50d7a163cb444047808e03be71b835703f100769c5801327ae059c6d8801d0bca179c02883fd01de15fc0e0c615251607041cfc45f075a44841c0911481df14ec3eb80510e6e36c4141839f28ba198407794072c450076009844b00390abe5c68b77055e2eaa225cdab064e36c41888b9b2b0500760b38013271636c400e841f883e2eb21ebc52512360abc490401d82ce004c9eb938b08960f7c249859106f61f5c35d859306c601d403b8db10ed21a9c35680bd017e1764089807d024a1d3c09e83d71ce21154141801d040652e45c8966f20c5112e3b486250d0e574c02484930b264f5c009816b089648642d58187017e35fc0d341878e2e061c1a946878ed2189424980792b661e546d881670ed216940b5869d07de1a8c35380c1013a07cc18c925e892736c43b480130c4e01d429d80bd0bb2124c1938b9b10a1124e3b4862700ee188429d80bf0b4a01d46d880bd0bb20494aac83df06f61f5c00984932ba61b2c31e8e71089e56141018bd08ce32ebc1098b7a8c9f015c00c464997b62ef45eb8bad16f2084ca0b447797b62f5c5d68bdd08ee28fa1b4cbdb177a161c764922b179e0da45e945e3920a1cc22c4c58928b9176618c82270621162615186568ac70ac45c74545a4321bb227fd28b2b3211c6875838121d9112e3d4957f2549107e5bc82af171d0f860ca9377031246f21c7c7570c9e4db442c419383260e3c5e3848518090e3e240848317950cc63ac833081730ca405c432d811a102a17ccbd725562eb2173c4f32b9e4dc2171c23b05ab1f5418c425f89e6010c00c420dacd22ee41458b9683832eac55a8b77178e063c5c641bf9b56073a026d67f009a2e0455f8b9317c22fd41b487da83631d0400695990f45064e5e08bf1090e2fb20c5c42517a105461b08d7e81df2f345d58bc7178631045e0404dacfe4edc23d8bb280631a9c077401d97022f842f1801c804b21242a5401d980e2ed45c08abf17ea2e4c5d1875302ba42f2009c02502a217242e18763003a004ca0e807d036e01dc01893bb009a07043ee818b0c22064c7ed81b1037e15b4238850f17120b541598c91079e32320dfc80d270906c61738c9a8317574c3b18005036e189c26885e927ca552427f8b9d27a24f3c196404d803a0094ae98031277601dc0a8876300260014882818b21fe189c2689093071e397c02641ad841a00620a8c01300fa507400e8151031600c40e081ad03263f6c9dd93d3004a549430886170aa6))) (q (ReplayFast.packedGroup 6 0x22442b340cd80fa14e429a852f09961a2c0068113026603345be4385823e051c08e88f32d2e0e14240848713ed0e16b2089bc823f036c03a807707be02fc05e811d09f2007408f94eb0e7e1b2c08986bd09c214641c283e10782228459f81e527161de21f0c077003a0d8c0f2875f0a3e148402092e5271606d21e0c44f011a35521c2c0bf017a0d841c2846f167e0234295840a870b0de40ab836f24524934810920f24860e142108cda823f036c03a807707be02fc05e811d09f200742e2861b0c26574c08f83c10d42228437486850afa522c2378035074a0fdc00c8a23264254a409983d79c5209246d943c1817e02f41e086cb022618f435e83c789c2113a1e0c3250541047e06d95d3003a172c309861b00ea0f7c05f80bd023a047c1ce943108de2cfc01a852b0cca0ea4a958e571c5209346d943a98d960b821cec4f906f2055c00686cb022618f426d86bd0a3248a4b7b845b0405055e27c8cfd00431204010411f81b600742e586130c36171403a83df017a047427c87350e82216c1ce88650d96044c40e811f09b61af428c81568043121c0104157803a172c06d861b023a184c22d95d30ca6264206dc11d09f2007444e86232ba6036c297814700fa077c71b96cd167e0e24265969711dd036e00e86232ba61714268889d017e047427c82830a020abc00783a901b60124038805d03be077410d8d7f20962a6c28c941d02ee4cac2278379071211b41118cfd0e3d036e00e86230b8a140400782af0752574c2e580bf017a04743ca8f310d2205c406d87710541036e268874d103a036c2008389023e0fec3d68452823f13e467e84db023e0fc483a411d89f21da40ab811d076f1ab41a9c6a705b3007416c861900ee30f216cc0bf017a01f4297801d09fa0b6431284f7187a1d1459f80710226159c13a42d989fa02fc03e80150a5e007430881df1c6e1e5459f813304ea0816102845684eb14e400a93490406271a08ec07d05a2149c2978db10ed213e414180bd017e09d41ef807506c60dec3eb82ab05b21ac40af88ef11ee23ac08e88fe85b31d04352856702250aae0a5851b02d2066213ac769113a188c31386b12ba60ff40af8225871223ba0abc1570d4e16442c986ad1b621da4141801d017a02fc9af938b044a0f341ef86150c3201dc03a928b2b322cfc09e96a305a20c4c35e8111022612c40068001276e0b6413a8453099e1e5c15583831c450aae63d8ca319420e9c626427584ea11ec2408cc2844b055c9af938b017e02f42c986ad0ed213e400e8501001e0894312874507fa18fc0e1807103ca07a46f982b50602176c15584e5080614641d085a90ad2336c53792e719cd089600e8501001e055c9af80bf017a1644356876909f21844ae986e901520124038805d03be35fc10d86031bba0a5c30282032af214642348b2f221205ec83140a98f2a3cc4054420794be299a0abc20700ea01dc05f80bd0ed20074112815703ca188439f939f2d461a5444d415780ea0f7c3b484f9003a171430985cb2ba61bbc4518353076e56140ab800d08890ede27c83530cc2113c3cb83b70fae0d2ca81863c876f0de401a948b0a323f3412490e282af574c30995851b3e14ac31a844508ce0dec0ab80010956496428c8f1d14ee3bb21a9c4e109ca15dc365866106f2540c2be422580ea01dc05f80bd07be0f346d887690506007400985f901ca1af4087811102260b4425887410e8a36aca81800d0e7e4edc35885c52ba64a3ca9980011afe5c5c04a801f06f200641a5802d0cc2012c3c487cb04ea588c0bd822484eb336c23a8ca0840f007428084d1055e188c007958b0b961da4313863f01b61d1440e85e72ba617140578275040e227427c80bf07121ac433086370c72136c04a84f501b214641a9436989ca1264229435387e231648268c8685c302341f6407f80fe12fc2608a8e824317142e586ef0ed204cc358833310461ba436e948b02410ace58d8213184d09de23596d5026e0d1a0d8c1b10bd605bc1e0927904ed0abe31180690f5217a471b85ad0c4e5c7496787330f4109d61038ad90c4d0886385807c841b06541b1923083db07b411041cf80ea044a0e0c85b026506ce38e81a68363056c6d5817527a613440e741af8d3a4a3200ec01d00262ada0b5c0970a910436006804680df17042648174809b04340a582ce803b00743b1816b009a051ca8181cd27a615c49af93bb00ce18a42798625036609d4b83404d80de01340b5801327ae07e40d8406f809a4e2c0b5801300de4a0c0fc81af0e7a014430a8f6d06a655c427f82ae835f05ac026806f03f2566400e8013035e101cb8387e50ec6178c0c985d50f460da40598e7b0e6a1554060843d25c506be0b5804d00de07e400e80130c324e140c3856d24320fac287406f82d601343f28881002607e4037873d0bce014431f8555035d01be0b5804d03f256649eb8283271600743b1801300de18941e68bdb177a19245eb8b790532158a037d7070fca1d8c30c855306d21512026d38b0026059c6d8806f083e36ac39d87450e8205ac2c88db127ae00743b18013050602fc356800d0382189427b871325c60f3459f82d1096205ec02641c18c32574cb6b879480df05ac6d8816727ae4e2c2bf801300de01441fe81c080df05ac2c885931b62059c9c5801d0ec6004c03783d7055e) (q (ReplayFast.packedGroup 6 0x1eac3bd92310b19036e59080db016650aa0f7c2b31935070e0ce88328367153464d4197ad0a43d2091d0f5006a083206fc03506f20dec716928d0a56207406f8832824300c422e801d0b8a1da401895c92b4a1fac313867d028e14941ef853b120e23bc47188f7023f0ee447f411d99ca321c67380a718b1031e0a0933d20de19cc57540a995da2da45b380a7160101fe71e805b9fee09248b4404bae1218b2018c01d006237dc025811d009600740188df727ae01fc15086ad0b26016c00e805900ee01c442a89d10385016e018804b003a37dc15085cd0ec630f418184f727ae01fc00985f926be02f405f928b2b324e2c0f2889b2a7206cc6d5800d1afe000401583831dea38ec770817b032d012e00e80310b9a37dc03f82a1018e047a018c0a90096016c01880d300ee5b04038801d00b202fc05e81ef07f61ab42c981c3034d034e0f4801c8153012c02d8031283a4d7c9c580bf017a4f5c03f801d0b961864ae98501001e02a4024805d00e207bc6bf821b0f421ab4b8c820308a613842008b07019b2d2c61f8213073d02a6025805b003a186428086170c221714018941d017e02f4054812080b74f5c3f281230ed20d4a018c05b00960b4405f93d7003a09d4018804900b201dc038864b251635fc10d87a10efa5b0430181ad063e13841e0808f2a163f6c97a8313069e14141578462806309d402d804b26be4e2c05e801d03ca033430a861d00ea00c4192834f05f6044cb8383a080630a840188312819b007471b805b00964d7c9c5807f00f20194069834f2e0e0332069d59925164f5c67080d3073d09d602d804b26be4e2c05f80bd27ae01fc00e80130bf2017418086bd07c238dc0f2889b0ed21ab494595992a72189403a8113001a35fc000802b003e0e0c77a8ef91dc210ac6e7405b80964f5c30b805b076e1f9202dc05b003a17140ef804b0c3238dcacc8f310f2a574c30b8611017e02f49eb807f0a0202a437586e905be09d417d83ed06ae4c842ed836907f21004157c5690c5909d60258617003a077c30c80bf017a184428080a90b8a048637582a081a72cd465a82131869016e00e81df009618643ca86170c22171405f80bd27ae0c041f0843f0d4e1ab416c86eb068e176a025c04b2cf6012c02d807f003a016403e941d00ba01249eb807700e202fcae98019055e22746bf808d035a0c7c52d83790bf6338202dc01d03be59ea025c07f003a031c02581e900fe031c025805b017e09d4309807f018e012c9eb95d301a6507409082a084eb4f5c00e95d30b8a031c03c84d10a0200fc54d8ce1071200d40748a88824302f400e85cb0b8a1da437786270266228c03a863503c2044c36582c50db9016e00e80d1017e016a063d3d713a1012e025801d018e048413a82a105f617ac00e80bd1136079213ac6230e7e36c4189801d017a057e03a875f02250486ba286210ed20a82063c01d1c6e4f5c03f85cb06c6031c728861307123382063c04b018e00742e585c51c6e4f5c03f80bd017e0d8c06981210ee20beca028891087e01d408986cb0ace13841d4840104ea0de40b441218096031c15040d3801a000401583910706393c01a8ef0818f00742e5958f0b8a1da46d888a30626031c3098ba70a01031e19387690c4e1ff403a80bd057d012e00e973905420c049eb807f00961d142f285e70bd651740af8661017a02fc35e889b022613d40f28075251e034cac3404b803a5ce415087691c6e4f5c03f8621009614944da89072d9a2674ae982132c45012e00e973905421da431085cb2b1e4eec2e286270602039471b93d700fe004c45180bd017e0d8c0b886bd00ea044409080c7251e35fc00095332e2e025400f8379003200b4025878f0f5e00ac1f39622805700ac59244019a1e29e49738cf282bf057c48343fb80921cfc9458d7e87db19a43d6948883871d140e1419b83362fa218fc53308dd09d618f932a830b1d3c00c84e10fe90476150807d0e3a1ab49b0407f80fe1d8c00e85cd09ee37dc08e807700e2017402c967b10aa5b0494595990e8a17942f382a10fae02fc1bb86ad0b26180c18181c3002a1f6413a411d803a01fc2e681e900fe00742e68c3d0ec613dc6fb828305a20a8401392e506f64e2c3eb811d079a047c35685930d4e1c7430a8711030a12c46d5800d276e0ed423d8b11183a057462943b5961230540ae8c4c823f1d8c01386210bca0ed208ec01d0606173461e850110aa003c6f981e480ff047403f811e83df00743f2864b00b201c402481f92b324d7c9c5928b11025c1c6bf821b035a1b2c73d953f0dba07bc09f81e287d730c40ae8c62819b07940da82fb054101fe066811d0fca5c1c27c801d017a02fc945935f03f24e2c03f804900ee01c402e805925d6192c0ec81df1afe086c365877d2656138428c844f02ae56542d48f77159d01fe066811d03f256649af938b017e02f44409707003a0fac192830705f608e403f861900ea079408983a1808206d203fc01d0ee20c949c587e511025c1c28085db001e06d40f286110aa6224437484c50c9a4c841fc849900fe055c2d483a087d7047415043e1ae720a821c2d363086e4e1c20d407f89f201fa08fd41d0541036e4098b1f09062ca2066c11d09f2007405e80bf01b60f7c03b8075023e149c03e96cd187a0d8c30d8613070a0334a1887410226) (ReplayFast.packedGroup 6 0x44018807710aa1d1406540d1814a00442c8859301a2049e19588870bd609dc40640d1814a05cc0088013014a00c40684123901a195c6f440d1803a4a2c2c885cd0ec613dc03b9599023e23cc09189a6802702949af938b003a00442e6876309ee56649458031250607bc0098075024e06cca1880d10ffd049eb8388810b9a1d042b6868b0b3615540f2812704da06d2009c0a5003a00442e6928b03da004a0f7c0a526be4e2c00e80110b9a1d8c27b9599251630f401892830b221c7408f8615041a04cc0068e2d01a607ba106c01d006200442e68c3d014a164408f80750e82096c41981a303c9047e2e6876310aa1df42f286570d69029600e80110b9a59ec00e80110b9a53ac0188cc70ec61884b75939f25060ff400982d1014a50c41e68b21166a0834ad18b08814b2b6429d40138b9a07a2008c01d0022016408f80130e8a029416c411f823e004403b86250e6600740088013014a016416cc03101971f9406542858b4e044a08fc0a500624a0c62a811e8447023c089411f8062004c00880a5023e0a1400e81df00fa185c30c85cb0b8a016402e9283084613145908223166a58c48da42858c2e18649ae411f814a00c49418c550062004400e81df00fa016403882af1065029600983b1014a1da400880770c4a1d143be8071050a13dc009801d00b200c4941959902e60b144198525120e23bc47188f72862047a162c905030e2e2414594311066259c4e8847b12b90a160088769014a13dc03b80132b3205cc945803125060a14479812303650a16008801d0ed200c4052807700b218943a280cb80e220ca052c013003a171400881df00fa4a2c02480312506029412d86190c22164c2c8876910be032c35a813d1b4e367c2d0971904e902960088013003a171430881df00ba00c494185930ed201f4052885f1d060abc1034277803a067c9dd40d380020e0c74540118022034c008807d002600742e286110c32185c13b879500624a0c42f8c5484ef004c30c87952b66007494586170c22172c2e2801100fa4d7c9c580312506217c2118fdb073206cc09187fe84eb09d413b824122fd09de120917b070245d213ac275048245cc1c1917884eb0e341c3824122e100460189283058a004462a413d82fa36aa008c27700624a0c009935f271600443b484f72b32164c2c882c5003a30f40f282750c2a01d416c813d062509d60d995b304ea0a1213bc0312506004c9af938b036600443b484f72b32164c2c882c5003a30f418081e5069e185403a830305b21ad413b883d0cd909de19982771b5605f43ff43038062004c3b4810b05b21ad418185b52a0a04ca1a7d5b311361892191cb49167a2ba41dc8ad286071da4375950506650b66018801d0e82096c164c1a310650b16009928b0589039e0738d62858b00c400882d100264d7c9c59283036607b41e683df2b320b141648b351616534459c42c9a6be0342162d59926be06cc06882bf8fae1ffa068c0d10e920e0c2f142af875a36aa0f6c03125064d7c9c581b305a256cc1578e112b32048c0f642afa6be4e2c018876909ee56640918285adaa1ffa091c18701a20e043a4401180624a0c0088c5500624a0c009801126be4e2c30c81230f5209d43ca8591003a185c30885c500624a0c09086e904b620fa13ac187171206cc1458c69079e3192091c619003a17140e240118026186430b861105a24d7c9c5803125060044211935d024606cc0f6cb35165a2ce4a3f8b0a838b00fc03c4123a6be061c3a4832303650046009801d0c2e186430885cb0b8a4d7c01885910022048c0e288f30149048e3ca95b3003a4e2c01892832e4e0dec0d988f30ffe0d5437440118026007430b86190c22172c2e2935f0afe00c4941818702460294008852502aa0eac3d48b8913a225840c7c213031d048e009935f0c324a2c2c88123006207169418312824700c4068818727164a0c00e972706f61d241c081b281a3071487540138026034400e967b00ee077c0ee84d100fa0b24166808f0a01036e03e869c81a3004c018928301a2036ca7595a518a9036e018928318aa00c400e93a702e214ec941812101b60072090c8e3050a23aa06fc00f01ba2a9a068c01d00260c9c01880d10c4630f40f281a100ea20ca068c01d00260c9c06f807d03c206840688075006220ca068c013003a037c0f081a1024200c49d381710a764a0c44e84d12b663cc416587972ba601f406881ec81bf00742e585c5024200c400993a702e214ec193827507be184c30d8b1b1122210403a8123164202cc06f839884eb00742e5958f00260c040908031274e05c429d9283113a1344ad98f31059e1e5cae981ed88de2c84111889f2369036e2e287ea8027007406d805d024200c494180130bf259ec0ef81dd277605c429d820718aa427c82990e903da00d48ca41c398aa02a4ad182ae81b700c4941812118aa09d43118075079a007461e873f03d2079406d853b038605c206dc31305a2315405482af01b6568a159d4bd2b4612c41e68afa855f2c5c5708af5014e2c6213ac12100624a0c00e8275062601f40f082af02e2540c03381c2855f0074941831303c24e2c29d955f040e019402091971d064a345904275803a172c09080310bf20d8c13a814702e21af49dd819d0d2109d629d80a901b643d47bf91bd20b600d42a38da50aca))))) (q (q (q (ReplayFast.packedGroup 6 0x529409a889a8753017c11e439d8b6a16cc3fe43999f9e09748a9438b8e12129a0fcc6ab03f105ae0b58838870f183c1cc436da4620db48d38383235d0e0657a821715910db61c5839123410a3e2c3828f19a90da60c4817b20c90d5e1478b1486ab0ca4431427f85ea1e0a109c21304fe087c5134353808216c21a7d36f26861c6a190cb2b15ee2c941728a28862b14a42908598860704cc3db849686032b44b3542d9879a0f52162ccf5163e087c64f42c3a276092c86f4213842629a2160c69d00f10afe2db92728573566c67042b59636326c10f8ce2802f114c22b840d099a005a159ca7114f21b0455442af89862d8a155c88708e5011e3b08046855340fc0bf914c8537148c2e9427784ee44620cbc00516ee4e6455a411982322aac2c38a30830306040cb422b8456553487c868f21f90a5e36783c884131944104401b9ece006c7e24293963633942c18ce2851f16142c08b168427289c1098a4e84ff289c10a8a4a84ef05fc81c426d8a3e5c8a019d0f121d640d48769083006643ba12dd50302e2019c0bb42338a62214a10cc40f081108361068257048a3f82106d16b04923fe2100c4d71f9d07e635283ef0cc107be5ee8bd7147e1e745cf41ed8cee10c20e6c21f0fa5049603e8124838b0bb4b214033870200ca0dfd4f50f0106ce1e896ce836314c41544185910e18ca09ec13d055d05ce320835680d701ac25c416f865613220b0c7670929055e0ed87c2827f056c0df412780225302091c3210fcd0486048971481db3f0412e90fc80a3001402840cb84ae09647f740c9800a3f440ea8f4280e73f1412490da807b03b4628828f1991009e01e8041061500762298457099e1032009c47121e100469eb801100264d6400e802701921734b3d80110162004c03980270a3e01dc00e80c90b9a004405894390241032601380770022007406585cb0162004c2e2802703ba4eec01295d303be01f4341828127a6567c41280c88197009cb3d802700ee004400980b100e6155428f87e5004e0074945812300b20174194877d0196048403880bf03f22cfc2649599030a15a467e4123804e01dc00880b1003a009c009812300fa049c2e685c50b960774341821927760a040ba852b291202fc3164127803a048c03e8501002202c400983290c461df414093d3099202142a185550c59048e00880b1004e004c00e81df03b2188c3be93bb27a60a02090c01300221df43e840938402051c13c4027803a024cae985cb0b8a173471b80110162009c0098329024201d40e7861b0c26048c0a3853900fa5b349b8854b291202fc2b382aa8247574c05883290d06072436586bd050202fc27088912e1650c422b839d02d21002090c01d0126574c2e68011104a02c40138013113a01e41409743286203261c480c88127004441280b1004e004c194801d187a188ca7596c5039e0a0435e81cd02661d8c0f4875f062501ce0b0859a804f004400e80270c3201d4b8384f300e607943af83a080e7009c3f2801100ea13cc35e80b106521b2c41286150c320f34945801d27764e2c0ce872526ee0244041855503d20b44060820308a60a0c6948caf054e4eda018c03105260a4459c403196160a5465c402780260044194801d1e6256cc01385cb09924f4cb814027802256cc009877d05020ca42b88f3100dd004e090802700220ca400e807300b2052c29e8012804f048404987690062052c01380110cfe0ca4091939f02ea059a091c7690296009c00e86150b2604cc14b852d0b6a0792090c01d0296004404987690062189431185930c7e08cc280411f81ba0062049c093002202c40188329003a048404980770062024c00880b10652047c00e412180be0a6c15b82c103c5047e0f2814b00ea073c36580410d7a5a82049c0110062052c00e8501001e023c117869109e601c404940cd883a10cc90640938c460074b8393dc80bf079415a81e88063004400e803100b2052c29e8329029601c4009c013022500c671b801d0b9600440a585c50d06173419480b1104a00c430886170c3204fc0909599052e3cc428081c52ba6049c0d882b90dba0a0c14e88450992021c04982d1062612a473b820308a612c402f811f19fa2fe40ab80cc823f1bb45c482b3019a33ca02fcb2100bd00c6008801d02961714018829d0fd500c600880b1003a172c0a585c50d0617341948123024e186c309829702661ba401881731eda05bc08f82c3039d05ce00e80110b96048c093861b0296171434183290c2602c4135836d039d049e058814b06523cc428084c9001e08bcaaf4123802202c419481230c36184c14b95cf039d048e00e85cd294e004441280b10b8a052c1948f310a0213440e295d3012608bc2578313062a13d2090c01d0b96052c2e286830652184430b8619052e56cc374857104fd047e95b86dd09e2557a068c64321824ada018d58b2b62003c9594013811e192a008c0312506004c0088c54814b2d3cb438b0e8023004c00880a50b22164c0938011002602940b98591003a17343b184f700624a0cacc80d100b201dc03888550efa047c3a282c5024103460088013014a00742e6876309ee56642c9859100624a0c61e811f0c2a01d409181e5034620cc09e82bf0b41029600e85cd0ec600c4941939f0c4217942f38ad90d6614ec090401381a200740098059014a) (ReplayFast.packedGroup 6 0x7743a2872f021a16ec0d88cbd27860844a2193bd0a1a12cc91283cd00ea593c3848cbf06e2080c2a14211997a1cbc44385f30a1a019c25992250e1e0a840f08ec9033a08420d8c1dd0e8a02f46fb81b11e6238041de41b183ba1cf408682a71bee397c2e780bf286230bc1ba814b017a1d141e683e300ea073c2f886cf0d961af40d842a78b8e17d42f983e3024d084639e85cf0e1256a43738518836305d40ee87450e7a0a0c10881b106e9084626e836f054e44fc1084217842e05aa0eec1dd197a1d942e385cf0b760a0c9e194430a1a48941e680750e121bdc1d580bf2cc6219419b43ab90ca30ba0eec10d0b8e37dc0ee80bd07565cac1decce119c6339464d8b1b00c633621d5c5bb079a0f8c03a83cb0756073c142926b0a4a01f44dc898f11820b4497443ab86560ca4a81854e83bb37dc10b80bd185e0cac03393c502de1b2c0ee854507c63cc210bc5251372085c4c7410d87562dc40868745008f171c2e78def0442011a086c3ab16e21d842e385cf006a37bcb6f870b0e121bc403e87fd021a336c2128000875700d41d58765017e48942868709082d0eae05f8df7006a171c2e7828309fe0ef402481df00b201c46bf807d00321e8410d83ab08de0f221dec0bd0f2a3cc403c858d02de5d0c05c83bc89ff16ec1e68ce119c6326c14984ff25090706387807d038113ee37e84fa83831bdc38181c108c311841be458d9c020de22c4c3390ee90cce19993228af7044c3e38132889b11342b7840c830b4dbc96181848aef10f471841b983725b542cb4211860208422b7d28708ad15b65958af715c6029c43e45698c6228ca2b1cb2b16522c943f48a28897729bc66d84bb19bd153e1f8829320810f0e11981f907864c8c19394df062515263b588a28a8f09940fc4545a6de55f438d4543993e33d45398c2905d24ba220cc3db227e44f420c91148a7b32c488345338466374c2ac882f282a0f2a0fcc2331ba607e41e143e782b636ac2e385cf07ce09fa298c68306e906169b7970b223a061228cc7830a9e1912278d4a70f2e114a274ca23062510962128e4a83f307e4a4442f785ee49dc53f42f785ee0b74645443d864a0c9c0b1419b887a4caa0b1c16314be066a08bc0a1022d0b4e1698a5685db0bb455084f086eb5af4150420f86ea083a202c405269215bcaff413f827e1e0a24ec49d09d113c627890cc81ff03fc0894337985233d464f8a730bc20cda287d71725620a82237c0b308de1cb439a873d038100860108cfc8a0f0244b4744338ab210cc28695870e12554227fd3af0c1113f611c964f087d13ee32d86f108c21e0a12ad1cb20c247148e7916504aa472227cc45309ef1e5c0e344f184b2433a122c4f104b209148c544f1a3de092c8b4418d8e6a1cf43a081c081cf063411d40218042039a1dec2931936309c6708b1b031e3162142c5ad077a0a12233c219038d0bb623386de81df03bc42740a58a3e14a42958aa1039100f601e80a485130bb463e8a6280db044c1bd806d003107560ea8288852b431c29f4287852a0a1c63944e9877a044a26dcab325562afa26bc70f2795134659a8b0b14562ccc25b88928983489426044cf91865b9a240c4811041132657c8a2b16761e7459a44c58fee1382261c585181113062639320897f022c11d4387816607041c3873d2e6241da25ccb2121e9054e5598aaf02a62ac224acd39092912aeb3985be895302cc76496f925c9041e083807d0fdd126659a8b3108ea2cba144cac305122aba24bcb2905122b8a240d657007a12042428c7919a111de930847704a6443a0eac295050e2e5a0e9c1d310520752134c5e102ba181c3cc8268811f023c1664495a32e09648e04493811608f223bd26121d107567bc81d523390bae1758cab05ee2982214d185049240821edd2590a0e10a41ed4471a006406420c902088db1a348e5429b8a620a6a235cca90b06329a0e6cce919ee2c7c67a8c9f0bbe0732175c2eb05d229fa231ccf319ea327c2318ce883eb19540ea81f488d30a042d8446784b2405a231c3d31125117e511801888bb2ec44498bec83a3480c0e84281801e0a04089404784fe15cc023415982b232ec17b8a6282b30ba40ac4105820a044a22dc3c52e5617b424e44598e9e12ba10ac005042911560088bb700a21eda225c14b0d7911166bf84378202044a21ac329011651da20dc51f2741085629288db042a24f2111c07d0c95022e0458222870b17bc3db40cd870a106c21a80cc88671dac3b2866888631bc4b5144238a3e14ac61b44218312387220ec0d70839107e15b810506250d5e1c1817b20d9062e0c5862c851f0a3c1ab441d899e0442204cce3163608546134407956a2f2c2c18bc888073fb4124916087df15641f786f10ba50a0614080dd2bd1090e7e3824321b9100685f8639031b023c045818d04710f3e1e780ec85270a4c8c68b370b022ce21fec4e11aa90fee12b824921b10fb66e190fe87cf15d40234235846a1dfa1f0cfc10492435a1efc65f24090cceb27833287ab086431642bf836e0afa1e8c051278a2eda00dc01b0046007c7a1433d995a481204ac33d01290f3e12882531fa50ae692d82b887930de41be85f12e590f0e0149204876f001460d4235876e08d488943b7871a0ec61c89136810f021ca66422b8456243a05cc0b90296152a1d6c3c50786)) (q (ReplayFast.packedGroup 6 0x340c23f8d6f153a35a2075cb2107ce160c1e2405b8542004402d814b04d609bc1e1806700ea01a4038860b1f9644cc7b580eb0565016e008859d2c0638f402d870b0762342c5b285871ae90f9e6858d6d08fe35d21e2c5851a190efe3e78238845308a41df43c3865211a2114c48708fa08a21dfc3bf07d212dc54f43bf9a1211ec6b5422994ea12dc67d41ed9a862cd46a28c691a66324411481ec876338ac34c40558a12075c4268aeb11060152091c123147d0a6e14d958487571564a4895170cd61a64039863724b10b5e88982d722650c7e00783f7063d0e961fd8fc283bb07743644123971e2f545ed812317a5029e5588ac5155e029c56142f38b5a4a741d2958b0db6037a16dc2f305b628921adc00502d50b5e2168fc8855f131418940a99ec6420c8778d5d21d50026054856915fe002415782d6838705d405281708287050c87b410998aa070c054810906b612c441e43a7a1de420c152888c86b74edc1ad42a7804e0782129c329087a31547414027804e19d2127c2a7049e094a12acdc304a904fe32d86f10dfa04fa0fec38d03f90da61b49688831b06349494397a942032a104c8870411083e2f8820e872b01741ca417982f21b121c7c14b0fc10dde1e686e2835b0c9c0d6421b802a086a026c12f00990dd6241838e86df1d841bb4359864a0c721abcc0717fa12f45224355819619bc92f423b85ba2ac20e2c2f3038a0b6c52a408f8476023c11c42898512488a142cd75066a3352129c25323e1032e14280cb0a390636396818c822f136408b43539542497a153d1c323310a16128824f04a63ff213fc69b06a909a60458236842f398c10b425982761d1494c4219a3d2096492742178da63fda0dccc97205506c609785a7078902ae98e871b02e1021e1c98e1c80a7442c347910e80770a0c01d85532d6e02fc05e859d010259643e085992b7e06e435686a7053a1edc0238053073e01dc04381cf0ef207843498dd2810f000400683831c75014e04096590aa61f043db80472cc60c542bf85bb00a6115c27c870f0ba1014e58f8c9f19ea33bc62d8c290eba19dc0558268808f30bc0c582190476021c180403b808e00ec192854700760a6419280bd017e06c40298389039e085c1b5883684e35a5c1ab8a64842f0e2403a8077064a01f40f08041003207ee04581c680a700ec14c829f017e06c4023805303f30bec08e4053a6220cfc396943100a6096c0fd81c683bf18b42108b2080a7119c27c80212d2e2c7a01dc1b1008e00ec02981df03f105a615188ee80a700ec05e80bf0362011c15380530a8e0c9c43b8e3080a7011c0d880bf017a0a9c01d8169185d002e00d969704ee3d2c2a8835910061e44a8d80531f6e002c13841cd8a620a820b4c32b0a8d00ee05e80bf0362011c13f833700760e24b1181cf05561af40b482b7062500ee19b827f03b600eca1380bd017e011c6178285042e0b442dd82332b9e073219bc3292a110736b3181cf1c0214041a6808705725aec0e6403b84fe076c05e80bf008e051c12d826b007620dc142cc2f02d500ee0ed81df00ce32dc0b7936f0d7a1f1c01d8313072e117a13fc0bd017e06c402382a7050a09fa153c07d071201dc0f08125054e1b642c591ca854f10f40b181cf0342167a13fc07d036e0a9c13f81c6854f0494175842f056a0a02142c0471ba602fc97b81c685035a241f641fbaa0605c4b5981fb0116067439241f984ca0f0c0fc813b0f2a14cc1f142178296085a13fc04900e2192c6bf808a849b2cec5998b3115ca0e9c57c4235853a19a2111d50302e207ec046869e83bb0c9c11b41b183ba1cf43a283bf1ca206c4034932b00f202340ef822283bb011c0ee80bf1ba6099411a837b0a4201a4b9680790b4e01246bf860283bb02f4023807700ea09fc140855904660994902952703ba16bc0f08823049a07e414f971702620c4c9478720850300d405f804704fe01d403b8dd3046609941bd83bb03ba05ac9ca82390f6e02e213fcdd306f90936a44841b0cd258ec1be42359ba6549c244415d846a0572124cfcf22a60934872422186260c9c2bd421180e61a641c8820083bb0c9c511859f251907061c8916504923fc2086ccf50b0633da023c1c1021a173c02383892c4608440ee82f528ba0f8c11086ce842301d403b85cf0e5e1cf46fb85c704223264387807d03c24fec150835309e508463a2873d0bea17c40ba82a106ea0aac05f80bd0b6241f4140820308a60c02023c7450e7a37dc2e385cf0ae639440d880470bea05d46d182a0838307040868df70b8e173c108962305561bbc13f83e70af9084601a8b710422011a0e0cdf7021a171c2e782850eca510c28680750dee21940e084272c45070601a821103810a166fb810d050602fc05e82a70712588c03a83e305560f2c1428001001a0e441c18ef0854f37dc2e385cf006a08440e084eb054e0574b28925b2e5a169c70042a7806a0f3403b8293229a4efc5448a8d282e298a108c001001a0e4472741b18ae60df20aed1330762444a086c5c70b9e04340d887611bee02fc3eb829d05ea057438587090de2197c400807d037630bc13f834b0be210142868cdb07c60ae41ed913282bb228c292888708e623bc4ae815d107507763b0922f28b906c60ee8745021a06c40ef807d1bee016403b807128861e840fb83bc8363) (q (ReplayFast.packedGroup 6 0x8e212fd28b00e2030409b80b106c6148c137422b8d6e051c10a853b0455093e10a83ce81e70d8c293803f01e656cc03c823d80ca07d633a80c082bf08f40a1c24f144503ce1b185270a46574c945803f29e203cc0f281e904be1adc06080af016614dc1d481a103be0d0497740f380ea0d8c2938523251600fca788285013e03cc11e815f0cdd03cea78803f25160d8c2918075050a111c05d852701e60d04912850d0bb21cac3998353004e139a079d4f1007e4a2cae983630a4601d41428441088e02ec35b81432592348413e80f319060c620a1d4f1007e4a2cae983630a3e148c03a82850176111c22085270cea07d435b92e50a760654590932b1cf61cb4641803525a631540a14195a96e07540ca4285818204dc058826f897e06ba12fc44729e2574cb5181e5187a009c19287410e661d1439d863a849f0e3c0a5825f008651c4193830a81274dc4ac48092811f315404740f7842a132c07b821681e70f0c079424586f20dec342932a84731c642de824e845f05240a582d500f902de2488562807f53c401f80bd251602dc038807700ba574c1b18227295a14842938df10396193c3a08ded001a0bf418f85d4816f004494580bd007e0284a78841d024a08bca5682450296112c408816f06c6574c26c851f0a42148c97b80b7060e0e5419b931f0472380414e826f1816162409940b78296532c03c927300d21a741bd9219016e1b34b458abd156a11ec55f4245845e00fc05083630a4e204421c84ec845f00fc94580bd29e20d8c29386bd2a86073a10cc21524e6085e15188da807f02fc01f41f5902e1cec3d840f3aba61c640fa824504320d5ca738aa10a460d8a063c0c7066a03ca0fdc2fb0991075e14782e9023104a6436812916ce2c4c5b283310b021832047c08f10d9071e56b8b5515da0d145a0408f811e04a6b3895a30251015602a84ab2cea59c419a812996222c5c14781d6811f023c59240f3851e11aa063c0c7078a0a12063c5870b06342a02ac4ab00aa023c83c969a80ab12ac04796712b460a3c02a8b16811f2d9c5178b1316ca1604063406d9586239455a405397a62f6c5de8bd903662f3a01fc03f00da10e405e94f100a60a641b195d30a3e148429192e5011e0efc0e3408f864a01f419f93110e561cbc27087b702520aa40474053807e4a2c0368439017a53c4287833700a6133491283632ba6147c290852306fa03cc0fd88950a2a175410b41fb80fa00440f481e32d460f9c96783ad05720bb2079d6c306dd014e18494f125160cdc0368439007e01f405e83632ba6148c0fd889500a601d40e785a30926071a029c515054201f400884ed00f209ac34e8455045e03cc0b1805317b507ee03e81e92d46140403881fa861353c49458337007e02f414e83632ba6147c290852325ca5b0c1c282a9038e023e25f90c7011d0aa603e81e903c60f9ca9f425d95862afc24384da81e70a4c929825d204500fe945806d087202f4a78803f26564ac473d872d0e6a1d0401a881d1c020dac0b5403fa9e2004401f80f3053a0a4c70e415f8b4613ca079c03f29e203cc14f815f244a0c24043415fa9e2057c0d7422987ce13b410fc5a3039d057e17d94f102d6012c210856c81e701b405e94f105420cdca2e80f302be48946f78b7106c614840dc8e0100d2116c24e83ca837300441f182b91c49057e18c831308720f9c0af84ec807f01b405e8011007e0ca414c826f037212341b185232b9e05bc7008c0a8373052c189841f045e1a74279403f829601b405e801106d605cc0b781b9064a0ce40898e01039e144434e84fd06c6148401f82ff153506e605e836b02de05c403694f100220a8419b945d022638040e780712d7606e43878707087e0ae402f8455069906e618c83132ba6017a0bdc2ab054622b447589030fda244a08fc11f02c305c4972825b02de14a405a411f855206240bd907a80db53c4228806d023e0a6427b411f80da01f408f928b29e2114405e82a1066e058406ec3f71d921a7400c928d01ba01040c296e482c353c422880eb87d2071a036d28b29e2114403680eb02c20c2495b81af82d6012c0028421156903ae036811f251653c422880bd05420cdc07583f507ee3b2434481af004a152c0b781472b9a006434994db01ba0c3a0d7c14b047a0adc0d740eba44a4a2ca78845107d206e41f480110c5a387426580eb06ee08a20dcd28b002210a45909029037203ac3478bef0b0a32a410f816a80db047c94594f108a201b414c94850f2e0d6c1f983b1055a012e0b5803500950ec62149029037205ac34780350842012c594435b88a21e5ca4281df83be05aa111d2e50aea088c12d40878c5a0d6c2ea406d823e4a2ca788451017a0a8419b831906260d8c28f852707ce057c285808707ee01b4764408788a2055400883e9076201e4033808682ab05541bb43b1876218b2043d655010e30ba1f4c14b06ee56e208fd4f108a202f414f829d023e13da1bbc3f9102e006208fd4dd29e211441b1851f0a4e156c2ab8ded28ba5b0c393831906260f9c1bb83f72daa01b608f806c87cf01c41a481ac86ef057c1bb40878c5a021c71243778f2e38949f3801100f23cc4034858d06ee05aa167c12d06320c4c1678149034214da1abd4bb06ad057e19395d302bd0f0eae996a30a2a1752094c817025200621d8c2ad21a6) (ReplayFast.packedGroup 6 0x73c185928d0a6e114ca85840d1cda0f8a055c00905a2017c00883e30122221c0b787bd28be14dc02280aa812300442ce8075079a2edc047928d02520a4c7d8408f98aa38b2036cb21011d002602f8011001248941a0831301220c62018c03100d9038e62a8427052643e2063c215042d00c620388e509850026018812d05a2017c00880c702ae215c3c98f311b62344c96983cd01c61d2c39682fb04ca0304098812f025a1b2c00440eb968e2b740f88b5a8013025c0e1853b1eda0022071c011111e0552063c031026204b402f87931a26031c61e81e5004e0302063c011062e168c15d8218806304c4096805f002200c42ce80c1018e166429385530b46009c0f2830e818f14bc33d85a329ca0c4a018c05f002200c435b8e130cbe0c4c048c4a50b4500c6097805f002200c404880c7028e14e415582e72646210a063c0111e620f8c0ab936f079a04c4097812d0b461b2c18987050df2171c2e7827f02e2315429d842709a100c679883cd026204bc168805f0022021c2d1830f03ca009c0208019011600c414984028123004418783190b4609ec38582ab1085021e0a482ab054630f4477927304b901fe04382a080bf00fc008807f007607a4008803f00fe00ec05e80bf0506017c1928299053e56fc6fb82fb018e4c04a4295fd230e073c0488453048a106c73d92e501c60474008829304e20932071d6230239031e03f8011007e00ec02f81e5187a0bec19c8df7053e0a6419280bd017e031c0b78113039e380427e889b00ca1a74276834709a60fdc1fc84e1195a1132063c07f002200fc01d805f03ca30f46fb8325017e04bc020874f003202341e3405f802200fc03f803b017a02fc06380eb244a0c4c1938c3d01c6017c11481cf0876142a075c0c7002200fc03f803b017a02fc61e80e302de03ac189832700be08a40e78e0106ee10ec15c84270b7a44d2075c0110cbe16741508329084e0a4c0e78e01057244da071c07f002200fc01d81e5187a02fc09781310ebe01041898019011a28d2063c011007e01fc01d80bd017e115c22981e5012205bc00884b5084e05aa048c1e50ebe126c04880e2810f02fc01f845307ca115c05e828300220cdc089849b018e1c1c189817b0b4501fe04381232622048c0758011010e56fc14f8299007e103c985833f094e106c656872b0e5e145497287b700fe3cc403c8e1106f6431c1c482cd032e0bdc140407f810e048c19f872f053203ac14f930b08364b943db8011094e14543968325017a02fc1e681cf037603cc03f85d50f464cac01a843b01d1048e0758011010e56fc14f8325017a06bc0ac8122835f052429c821505464c8c3914123810e0ce407580112b7e0a7c14c8325017a00fc0d7930f1c220ccc091841b195a0dec14a838924e62ef2091c087064a0a7c19c80eb00220a640d7930f1c220ccc03c80610582191c05e80bf007e28d417f837707ee0ecc15c81ed0dca048a0d7c0bd017e00fc0088075039e1b2c2d1831702c228d426b865b0cc61bd4104808d0a0e103429f83e3070e1b3c2dc4159a60248940e781558b460c5a075c087017e0a6400895bf007e114c3cb81ae810f02fc01f8011010e4d040aa80872682004491285d7007e070414e80eb0836461c28a837b02b20a4c5de86d923d503ae0e08329010e4d0403e80bd017e03aa0e0c087268201f400892250bae02f405f803f05425aeca6e876b00ea0f742638515018e10ec12281c1064e087a0e0c03f081e05840b184552c460a02063c453066e5174abd80ce810f02fc01f8011010e031c0aac59d053a1ab427c40c7817a00fc008815506520a74142808700fa055405f80bd053a07041418011025e168c3a78f3103fe0f3421d838b0a1e14542ea80c708aa09ac03f40c7818e451a0ffc329007e113c06e83c083830ca403e80eb807e114c06e80ea837728dc50f8a3d148a291c1588a3882ab02fc00881bb02aa0caca998bb707ad05560dd808702aa0a8405e803f081e00441158515038205bc0e78171176e0574b658280838300440dd82a10456021c03e81550a2a02f405f803f081e168c79880f302c605841e6836908aa0fb426d81c1221506ee04380bf007e13e20aac2a1017e00fc32f84f8810f02f405f803f0022021c2ce830f06320a7435686a7064e28d422b848d0f2e07fc23282d50a4e168a043c0bd017e00fc00881bb06520a74187831902aa1c3414285a3056e1ee4012808682ab02f40dd830f007e02fc18c8a3502aa0a74194801108ae196c137828582de073c7008bb702ba0ef2137c329007e04bc2d195cf07821ee40124155864e05520ddc2d1017a02fc01f8011061e0c6415083270da228d4b6f87611c2651740dd815516e219f422a80cf00ea01a41c482b90eee29bc24f8cde84bf0c3c193853e84731cb439a942908921c4a115c5590cbe1aac35288988253175417c40c7818e04a415e9653066a0a3a0fac3e307460ff209cc4ad078103ce098812f011642fa01fc0f3014200fca78813900ba097a09cc0f3014200fca78928b02720e5435b883d0182135409a8137016602c413481de827300fc079928b014253c41b18523018204d414240f381e600fc09c805906c6149c0a7c53703e904e600894f1007e4a2c079822b2762574c03b825f0176111c22086750a16053c09c8917064a1d04399873b0c76)))) (q (q (ReplayFast.packedGroup 6 0x29629d88ee81270df41e485290a5e169a03fc02700bf002401f80c1025a02bc0598055045e00ce03b80190ee600e412d845500660e7c4158c5480ab01dc1be83c90a5e1dca013c0bf0086002401f80770022009c14f8df705f656fc08e805382ba00d41c44027801201c401f80491afe02f408981d90f7a01dc02c801105425aec01386a70d5a0a3422b856700321bec246852f0a4e34042fb4027801201dc15096bb00e200fc0248d7f017a044c1b581d900b20a0c008807f0cbe0c4c15781ad01c2009c227404d87a62c92021c009009200fc05f80bd1afe2252013c3e502f5005e3a18aae8013017c004807d0246002403e805f0086005c19484f3106601040f0401780be002419d804300be002403e803f0022005c35080b30182027c33a815f004e0134221932b1cf61e943a084fb2911013602f80090086005c05980530181009e03e86750f9a01540268de9004e079a026c0b31142167462a804c80ab01f422181e726561d04013404d80fa103c026825302c6467482991931ef2455c8cd919f2322009c84f8565068618bc6a987f8809b08e40cd8718802f002403e8011009a005c02a80930892197ca6e80cb00f1024e02a800900fa017c00b80431bd20a9a02ac00900fa017c00b8675013e02ec026804318aa014c85f84490f9a078409c85af0742009c74c8733027a1434590405380fa19d404f83970286497a00bc04d001201f402f803f00220304057805300aa16bc00b4055818202bc01f80110dae16b400bc3df0d6e020400b4053801201f402f80c10a6e0134021801103c20684055404d808600240f44043801201f4026804306520292021c05f00120cec02f804d01660304350866f1142010c004807d007e103c22a805308864cac3d287410d0a3154013882f054a02a2029c04d00be1a840048354809b010c079805f001201f402a80b109e603042d1804d0ab22a94049404d80fa13cc2d18329106601040088053018a013202ac05f00120cec02180f300be002403e803f0022015404f867501ba156485f813902e22edc077865f0cb25ab460082670b32037c062853b02a503be2ce8c550a7612e206ec011007e017c004804300aa01f409c8bb708ed0156060812d015e037422982050f2e0b2c02a86b701020c5400b40dd815e04b403e8559217e037432f86592d5a300441786d681bb129c035d34d00a9010e004807d00be010c194833b00d6029606e92b080d7002403e804300be02c406084f30b4602941be8329106601040e8803f002201ac5529359156e2ef4144859d0db214f2035c00900fa010c02f80b1018213cc2d180a506fa0ca4419804103a200fc00880530b3a03bc23b836d0569014e19493590d6e0204249404d8baa1252021c05f00120cec02f800900fa04a402680b31142030422a8675088649b49958e7b0f4a1d041228c55251a009c1d781d300860e9a026c0090a2a01e4094807d002201ac2248139176e01341ee94dd00a504e619580270f790136094806b0012017c05d8079079a14540088bb702e2013432f81390aee044a09cc00900fa168c0f7406b801201e4094807d00be004406080af0a6e42fc09f813900d606a402a866129ba1dac33d84c106e504fe0088139101e01ac1a783e282732edc30f404d8a2a1754026412980be002401f851509f202ec04f812902261ccc3a28327027a07740a941298012017c03e85a3072d03ce00892250bad032e1f18dd306fa14ca055cc5501965474065859d00fa4ffc201816303ae5ad409f853a8127072465b809280ab167462a840327fe0714018404d9b76167428a853b2ae20152004c05f002200240269225068202ac2eb823304ca461c0798123826a08f2079d22509e60c4c19382f3144620ca055c05f009a0d040918075015603ca091c05f009a0d049128123187a0c4c19381e5034220ca091c05f009a0d049a040f789e6202c3de404d80be00fc008804d026a019403a8069018219d429781470a4e5b342cc80e38a760892067c27904fa15e40ba408f829648b434e404d809a023c0ed800900be00fc00884f300f2096c06783251bee53243c9830b251a13c419e81de819f13cc0ed80cf0e821ccc3a28137001a04f411085c70e16173ca7283e30b3a2c8462a820f10820632067c11306164a3405784d704ca0f8c1fe883307461b5a047c04d0012017c05584f300be01340558009007e004404783251bee0bec969811306164a341348db10f2601e461e872b015e14dc1fe81f508b204e421d81de815704d403280c1187a19d2047c05f007e0044055832b0e821ccc3a28137001a0884a72808f18aa00d40698c2e8157004403c804d187a002402f803f039e0c2c9468833015e02ac0fa84e88157004403c83e3146a02ac111859d28be038a055d4e50cbe1d8451a873d07fe033a026c0ab00be03dc68992d300f256cc3958065018219d418b81490a5e14d4293804c81ef00240558325039e00446d8805f0f2601d494680f70a6e4b4c397872b015e0c2c689803f07c60ff40fa83cb095e04e401a843b079d02ae00480ab065202c40e780f28157002401f801101e601d4055848b0bae09b410583e30e16135c972945f0ade02ec12f82e281e7002402f80792b6601940608675071e052416a40ab8012017c01f801100ea02ac70982310d6e37a4146822f0102) (q (ReplayFast.packedGroup 6 0x44c05f800303ca010400c808b011a008414f80ad0406026c70e402180ea004401d8077187a02f408981e500820064046808b2d46168c05f80030a1e0c4c01083dd0eca0de464c86fb0e1a157c10180d10602067c4328549091e0732010c011007601dc61e8075017a044c2d196a3062607940208019011a143c04586cb017e0a0c1e68003004205ac38687010dea1064230803e8043168c18980bf002200ec00180d50e1a1bd4010839d10020e82010c50f017a02fc001801100b6026c010960280b700441cd83db26ea10a42ff8aa300b50356101804b05890346b118cda807f588c6798595007d01fe03f82e905a500fe4498c9e804b4ac4068802480273274b2f830100260a2c6378c7107a631b2004c0090642182c109803f2ce20bc417280ea81970074181403f87022c0a00dc59d0526109c8a0801a807b167404d803d060243e2004c009040e16fc01f81c68013002458f403face200fc955875b0fbd02b60018df70a0902a608c8a2914fa160c53d40a78a5e149c2cc4017802e16146018be3172a2e0c1dc8bf6802f005c55f40a1828e028204dc09b1699028629d88da813f0d941af92730a42431a04dcd650219024600186cb0659021e00883d080f7000c36580e1272101ce5618abb143e0dd455f4063961228a458f80ad164501862a8921a80bf327c6798cf719ea018c674405d85b608ec50f403f96ca2c549c68a30804f0b54163401d9816119200dccdb1a2e34ac69281b31a5900261918b4a800f147c0034003802200fc00480a10006128c013805d022e0e5420e812505a20c1c060883d026a04dc05780b109aa56cc41883cd07c6006c00e859c803700e40b888310a760424ae4801b0d6e00d429983cb2afa079200ec081062a007436e86610d520b7a013c0090142000c251803f0022009c02b807701821eec057852f028e149c10a80a8804f000c00480a10a260024001883d09b2150400480a10006030405884a3083a20f426a801107c600e40b881250916136401380d51b621e4c29d8b21296e029a01cc80f0a89009e0048003107a135400883e30142049424584d9018202c40578137025a01d416884a3007e0c4407b8091176e05c400d8081062a542c25f801d0cc215ac1e582bf07c2009c2d082911755009e1f0869900e60e0c121401b8d6e14ec85f83e10d3201cc10083910b41000e00480a101ca00fc2078011017a009c0db805d007610740928307187a1af4271816f005e5c9c28082b900f6109c00d8f691f92000c3c6809a805f004401d8075039e0f8c1d780010e8a06dc0f28d7f2afa007c1e580351ca64aa471f4027817a0024050803f004e0124038802f00fa35fc0e5402f80921112013c0bd001200fc0088027295a3cc43ca80790e4205bc700806109b2175c15c85fd156e2f645e78bd7177a0edc2c2886f06ce0e7a013c0090142049405e803f002201d401780270b3a1ab417785d8805f02f400480a1007e0c9414f930d020a13d42938bc4804f002405e8075079a0284092803f00221764050812505a2489426c84d708ae204432f8086801300440048027065202c41a4807100721674017403981620ca414e8479106500be004807700e2009c0588329069200fc029802f017e0a6401c92250a220bac396805f028e09ac0d6831316360e940c4820c80bf03e42d8402f865220cc0a3802e807300fc004807700a6009c03880b106520d2400880bf053a0a6401c814704d609cc3658019035a07fc18f828d011a4f34021803b09c207dc51a86ff0de6078c9fd813280870c3c5ce820d074a00140184039853201c4279807701620ca40088b1b2d160ae4a2f8c2f01720a8c04986cb03ed00be13084350a761f8c00c40278012012401f8011004e01f403880390b3a00bc02c864b0cea14dc06086ad0436114a017c00900ee004401c859d2d76009c017935f00fa1154021809f0cea02ec3b9834904b20ae472140438086009c02f40398012009c03e80cb007201640a74039801201c4013807d01be00e40d6853701b9037e013800901960cec03b807d007e096c22a805301be19d405d83490a760c9cb5a8e3081bf009c065805f8676017a065c00900ee01c4013807d009200fc2078011050602fc05e80530196064401c81ad00321e1c06e81b71afe086c365808b01be056c45080ef074a2db46308cff1a0e3224a6a94cf27bd037e02980df01df321c16e8a6e81bf0da41d2803504a903760b08ee4819700fc0138011019600ec0f140cb801200fc03b8053002200243de8197004e032c1ec8325064e2e72065c7bd04b60fc481b407fa4422982013c009007e0044013807f013e01dc06581d90c96096c29785270b32029602980a4819701fc00480bb00ee01c4013803f01960c946898793061608740bb831700a614ec47785a2819701dc0388011061e0c9c10e817707ce115429785270b32014c0b4407f804e002401f84a300fe0c9403880770f260d0468992d30e5e032c02c81d904b614ec06e81130a6e014c47740dd8022024c16c81fa8197009c251807f00124b4c3978d1306821e4c01f80c1015e015406540ab802202aa065c0c1025a01dc029807100220c5c07b8171032e02ae277853b05b101fe03f80270012012401f801100b207646bf807100ee096c0608833015e02cc2978527055602a602a85992c22) (ReplayFast.packedGroup 6 0x1fc287801b008e00e4a21804f09ba33f42364023808201c430180c3000e014c024828300220b440ec80252d760a7414f8b1b0f7a05c4b4b968b185e0ae49e48a6f04ee0ebc0a0832f0fe61e7c07880f5004607f2012c00700a6009414c8df703f1009602081d9000e014c0388603017e000c150801b110e0614a1393c50e9e3b24135872f0976144426e8cfd0851006e0038053000600446178025012605a43a781f700e2000c008864b011a006a028cb1f193e30a404d8cf3031e316a027c05f163d011e05f823519f2080c04d91f480830044020803b03d10106003930f002202fc001804105320a7c70880ad06720bec02984fd08120372020c00700a6001c02096bb053a3cc4023404d825e024c0d88521052d011e003930f02e2004461780bd0006380401782b92d1501060038f310542001c9878011185e02f405f800309e638041de9443046a023c0b5402f964e2c740268050805b004416c967c800f0044003832506560ca409b8dab005a00bc03b8bb7010205e402080c11c5a04f4aa78aaf04c638a2020c00700220cac0168325176e0c9c05f8db3061e095c718402f805a001c19583250006004403b8bb71c9e00bca878179006100be1958325176e393c6d580bf1b6605e40bf8abb0132287a016c007001a04dc399874100060044017859d062a0084356855501825adca18813d093214343e48dbf2d45008600193470002004418a859d00ee06dc19387330e820cac19286b5017e00ec6bf81e500c2007c0da802d009e1e44401835d0042598a017c007001a04dc194832b064a000c0088077005e0304a87803d008e01041b08000808310ac0204047aa1e00343998e151042143490b8dbf03d1010619483251d4a3cfc1c89656805f000c1b080bf00ee001c09b873b0e8a04ec399813106521d041928011007607a40f2953b2a860a84110870d29ba12b401740218022109a003c0030022008403b8075000e4d1c2ce8081014e1e4c419806b2a16212c02e8041008e1a8c354855508ca04cc1f78081063a016c0318515083203a45204047800e01d4008859d0042011a020c455010e15c4020806e808f08c40088081014e01aca85879300064d1c18e88df26be1edc023406b816602443d2405d800e000c02e80110b3a1a8c2aa84650d5204cc040866d00b610c202ec011000e16743eb80750042029c419800f0f260204001934704621a7c9e98167008f0c74004c047079d001e03a80210006001c059805c800f001c03b8021000600441bc93cd06fa0f74004826d0a762adc24c94b6801301d4010800706fa14bc419800f00060de429583bb07ba4f3408d803500ee288c11f853b093240f487a90e104c62b92003c0750042000c004800701665b549468ec901aa50c473d80c10e5a1a0404b92d32182024407581652721001e03a80210006001c058805d863a0302003c07500060c74010807500120f3406080af025a000c008806d0802001cae493331b6201ac165805d037e01bc211830480bb05c45db853b00ba0e92035d333025a0b3c18782d50cba331c0a486ef035620ca003c01100da04b43348d13000e01aa036c6b7079e001401893f903aa46f2004c0750042000c008800901665b5494680d5095250c473d80c1010a14ec340840b06b20244155807a808b221c06c400980060d84010807500060c7406080b1015e01dc1e6801100da01f4b51833b03c220cc070819d0342068c02286472aca10cc2ac81710ac2037c29d8cc72b9212641e5800880db000c18e80ed00da37dc6d8866880db000c18e80c10162100405780072b924ccc34f82cf02e2197438582f5069630f40f282c90a59001e1688011000e19a43c292e50e02143429d806c81db030405880af0d6e03841a082fb046e077a070c6b7018202c4001801118aa0db40768199185e036606c883281bf004401e8c55037903660ce87bc816f2efc51e8bc90f7e2eaa031c81f0de6051202dc59d01021a8c2aa86a9103e119440440518b42016a010c00306c200440108075017e02f40e780510b3a56fc04088df0d5a039c075816a80a302f40e780bf00ea01dc01083cd0006018c05b829900a201f498585a30a0a09a441b4051853e0a6405e80bf06720dac02880050421014610880110062000c01a8051042a1b2c1708e7b15be580a05bc3cd004201dc03a80bd039e018c05f80b700fa168c06f80d911be03ac134821081b302fc03a800300220a8401880d903262b7c1ee96e506a23b2206cd1eb04ae408a05bc0030f8a0c3c04385a301c20364b11852f0a72102c287837c80c702f4001801100c60a6414f80ef00fa4c4498586cb0b46137c156811f016d03be14f8299017e000c008836b01e6249401880ef0b463874a42870d062d03ce14c836b053e02f405f800501ba1414003870b05fe4b949399591076503be01881932c0503ae008821508aa168c0b040dd8492598c04d4063817a02fc14180030022037403e86cb0b462e74031816104d6237c06f80310419037e28a87b30189018e22a836900c5037600187c5061e021c2d180e10546018a06ad4ef024239ea068cac3090a2aea02dd6372cf900860018011007601dc03a80bf017a30f408985a300421674adf8081062a1ab446f81e50122124c1d0820326be1a5c0b5803f83160b12010c011007601dc61e8075017a))) (q (ReplayFast.packedGroup 6 0x2e003812500ea00140018011072a305c18680c1015e02cc0588237008a05c400587b52aca14ec1be80192c4616840de8b1e803330bc180836d04a209047ee8fd708263f7a005c6b718aa00f4b31803506da30ba002c007017a001403881cb086e01f2002c00306c2001c05f80051e620444258807900d2019c032812502060a0c07280030022014c00c819700361e1438682350f6a00a414f829b02e2049c863927300160dec016401b832e0a0c0129663053e118a00cc007017e0494141800300220e54183830d007630bc231966300524f72002c0bd017e001c001801100ee01d40e78125044e041406b86bd0a06149c1af80190a36033428b801b000a031a00dc03b18790066003800300220c3498693c3042a10640954015813a005200bc10b01b603fa00ac10701f6361c06d400f82e60252003c0030022001c0078733026e36ac0068511002e15fc9a380810b3a000400a8de901821554b5b87d7269e126400c817d01a5006624c8dab06520cac192802b076a006c23a841318ba0a2c74a4017800e003c3998511001a0ca4192800300220054a878481002e3a7c1c98e90802f20846d5832906560c9401583eb0906014200ac0bf001e001c0018795002701240a8400f801e019c00381eb0a4a004c05f80191065004e003800f002a019c0f585250022167400988df002e008c4194017802a00442ce88df001e07ac2928315002602f40b785a3016a1ef2009c00f03d614940338015000e000c008930f0a020164057808b010602346ee9347048e20cc2ce929b2b7e1ab4b5d95990572080c01f82c2801f0054008859d1b62003c0088bb70026001c00a859d2d760c5400193470afe0c7440d812f00d201c4863802705aa5664062839f2d022e7405b4013802600549e980110b3a059c0538003268e003c06080af0166542c00b87930065005e00980c1026a00e2009c01527a600442ce8167000e5aec040800f00064d1c05f95bf0d5a2edcb31801300d2039c0b54013a68e15fcacc839f003600ba007c003002a4d1c00a80110b3a36c400a801727a600442ce8167000e5aec05380810006140400780af10660304034807103e6022400e95990026051402d881f0de207a2009c031073e00bc0c38013193a0a442674031985e0c0413a84ce802f004401d8016803733cc6148c5b031e327a00bc0150022167435686af0d4e02f405f93d302ce001cb5d80a7062a020428082a9001e005c038860301ce01ac02681b8802f004403c81e500d2032a00ac007002a019c00b81eb0a4a20cc007801b00060c7406080b10047019c3de8079035206946f8401b83d61494325930e803300dc1854015802a005c00380030032006c05d831d103601c4067805302e20d7c1b29407013e14ec35b80d10329006e00a80170006004406080b30162008c0188019802a005c00180110032030400d80b30162008ea03806c8033004400a8197002e001c00180bb063a206c0518069019e02240b8853b00325aec6d8802e8033006424b8341104243d200dc011002a065c00b8007018204d405780b3016205c400d96bb2b9201e402a80aa803703040588171016602bc09a8011032e001c001801b260233f401183d50cd25594200934b0e1a18042384023963e0a1c0114031800e014a011cb1f1852026c2508c5a802b0054001800706c2014a00ac0231b6200540088c2f000e005c001831d018202bc0b485008047005c0018015063a030405881710166008c6fb8341067633e467e82fb0bc60c82011c0170006005418e8011185e006e1e780c10162595c05980070006004433484012886014467e84031fd602640544015802e001c0018011026a019403480c1071e033c0b880152d7636c4617853b005d005600b8135018201941c780cf02e2000c0518089002a04bc00880191bee0d0419d92d30cd233e417d872d06fe33f41908181229500666179657007a43d481a90f921e60ed40548411082a104c17490f721fa43ac0b690e8802f005c0f58525017a05bc2d180670036006405f80070006008ca8a805302c209ac1af855d0095008e02080178036006405f80070006004401196bb053a0a7c5db805306be147c291855d002e01c4073804a802f000c008807900d2027c1bd87d7002e0e62011c019017e001c001802300e2180c029835f0a46149c2ae85a30926012a011c01b0032001c03c8283000e000c008805306be027c28f803102ea008c98081932d2e01ca011c00300220a845db80b915be451a00cc01b017a008c0f5806702de14942d18019053a01040b09514803302f4011816f03d614942d18067003602fc00880470692545400c816101160a640214047804601060338039800e01e2011c02300360f62011c0110036065c05e80070006008cb5d829d053e05c47988e01005e5a2c0a696808047001c79880110036065c05e80bf000e000c7008113004600943349443280e0b5cb4082b30756026406440258046065cb31809f00620e62011cbc1029a2c7a00dc00306c2001c020805300e2180c05f80030022008c03e864b0e9e168c04684bb00365aec14f84dd00fe473434682c52211006e00180070082014c0388603004601f43a784bb0b46006c6fb9301015a33e417b84e523e1006e0208071004601f4325808d0c06168c3a7800700a6004405f80030542) (q (ReplayFast.packedGroup 4 0x12c4141813b06521d0400182a10bb24f0c3868def08ba4d1cb314001800a04dc00680c106520c94001801105420024a9994070d5a199c000803b003e00046d5800f085a376c6ef8db3072217fc0c18a50801f0cac192830107ad0026002813701820ca419281b7001a04ec00380e50006004419b9347010200840008d7f0076039c361801f00c20e3418d4005800e000c0048015001e001c0048057000a004405387ba801f001c004800f00fa072a007c009000e04040388602801300140088009014e003c03c8007026a019433c80c0801f001c0088005014e1af42ce8003017e02f414e810f0222044c0b78e010d3a0074acc81a70fae003a004c005000e000c00880a70b3a01d435e8db1039e0c2c27980bd021e4d7c00484550022016c1e74009800e001400880a70d7a13cc0018081251a542c185859d1b624d1c022830d103e0022005c22d2a3100160038003000a002c03b81cb06c2051c052400b800a001c001800b003202ec04e8017022a13d407e852f028e149c700837b06be038a00cc00b000a144a005c007000601d4005830b06e203f408a400b8016000c1b0400b800e049403a80050006004400580190d7a2044279928d00da1e1438687b52b9236c4972837d0f6e115429d96230a9a2c2200cc1490a720284127882324e5) (ReplayFast.packedGroup 2 0x440018007000a000400480bf001a003c2aa800b01025adc40f87d7278604f424c400f801a543c70a866927862082004c005064e0ca40009471064a02fc6f48c551cb6092c7524001800a04c400380030002004c0874001800a000c0098005026e0c940008795079a03040bc8dab02b6115400381310222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39213 : (runProg 6 (evenMask 217) (s39213,get4 s39213 0) p39213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h68 h72 h76 h82 h88 h90 h102 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s39213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7131,(R u1 Z3 1)⟩,⟨Z1174,Z4680,(R Z7749 u108 108),Z1174⟩,⟨Z2125,Z5411,Z2125,Z2125⟩,⟨Z2875,Z6288,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z426 1),Z3858,Z7396,(R u1 Z426 1)⟩,⟨Z1393,(R (R Z5157 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2253,Z5659,Z2253,Z2253⟩,⟨(R u127 Z3056 127),Z6448,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z705,(R Z4232 u84 84),(R Z7513 u88 88),Z705⟩,⟨Z1534,(R Z5254 u84 84),Z1534,Z1534⟩,⟨Z2475,(R Z5777 u100 100),Z2475,Z2475⟩,⟨Z3216,(R Z6610 u108 108),Z3216,Z3216⟩⟩,⟨⟨Z975,Z4486,Z7617,Z975⟩,⟨Z1819,Z5323,Z1819,Z1819⟩,⟨Z2664,Z6032,Z2664,Z2664⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3670,(R Z7163 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1205 u8 8),(R Z5058 u84 84),(R Z7777 u108 108),(R Z1205 u8 8)⟩,⟨Z2145,Z5461,Z2145,Z2145⟩,⟨(R Z2907 u88 88),Z6338,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u76 Z498 76),Z3883,Z7425,(R u76 Z498 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5183,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2338,(R Z5711 u100 100),Z2338,Z2338⟩,⟨Z3097,Z6484,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z731 15),Z4270,(R (R Z7534 u88 88) u108 108),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5271 u84 84) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z5794 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),Z6664,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z1057,Z4544,Z7643,Z1057⟩,⟨Z1911,Z5356,Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R Z6084 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,Z7007,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3733,(R Z7317 u88 88),(R u65 Z237 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5081,Z7831,(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2171,Z5491,Z2171,Z2171⟩,⟨(R u113 Z2956 113),(R Z6372 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z4150 u100 100),Z7459,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1490,(R Z5205 u84 84),Z1490,Z1490⟩,⟨Z2361,Z5731,Z2361,Z2361⟩,⟨(R u63 Z3127 63),Z6532,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4308,(R Z7554 u88 88),(R u15 Z761 15)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5288 u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2542 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),Z6708,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u18 Z1081 18),(R Z4588 u100 100),(R Z7681 u108 108),(R u18 Z1081 18)⟩,⟨Z2010,(R Z5375 u100 100),Z2010,Z2010⟩,⟨(R Z2778 u38 38),Z6128,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3525,(R Z7083 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z300,Z3797,Z7343,Z300⟩,⟨Z1341,(R Z5138 u100 100),Z1341,Z1341⟩,⟨Z2203,(R Z5614 u100 100),Z2203,Z2203⟩,⟨Z3005,Z6408,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z660 79),(R Z4196 u84 84),(R (R Z7496 u88 88) u108 108),(R u79 Z660 79)⟩,⟨Z1508,(R Z5236 u84 84),Z1508,Z1508⟩,⟨(R Z2398 u102 102),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3194,Z6570,Z3194,Z3194⟩⟩,⟨⟨Z934,(R (R Z4434 u38 38) u102 102),Z7575,Z934⟩,⟨(R (R (R Z1760 u66 66) u100 100) u102 102),(R Z5305 u84 84),(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R (R Z1760 u66 66) u100 100) u102 102)⟩,⟨Z2594,Z5845,Z2594,Z2594⟩,⟨(R u127 Z3291 127),Z6945,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z4624,Z7715,(R (R Z1123 u82 82) u88 88)⟩,⟨(R u72 Z2076 72),Z5393,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u63 Z2815 63),Z6164,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,Z7104,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,Z7136,(R u1 Z9 1)⟩,⟨(R Z1180 u88 88),Z4692,Z7755,(R Z1180 u88 88)⟩,⟨Z2133,Z5415,Z2133,Z2133⟩,⟨Z2882,Z6298,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z441 65),Z3864,(R Z7402 u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1398 26),(R (R Z5161 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2266 u12 12),(R Z5669 u100 100),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3063 127),Z6456,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z715,(R Z4240 u84 84),(R Z7518 u88 88),Z715⟩,⟨Z1541,(R (R Z5258 u84 84) u100 100),Z1541,Z1541⟩,⟨Z2479,(R Z5781 u100 100),Z2479,Z2479⟩,⟨Z3220,Z6624,Z3220,Z3220⟩⟩,⟨⟨(R u18 Z983 18),Z4502,(R Z7625 u108 108),(R u18 Z983 18)⟩,⟨Z1824,Z5340,Z1824,Z1824⟩,⟨Z2668,Z6050,Z2668,Z2668⟩,⟨Z3373,Z6984,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3686,Z7167,(R u1 Z102 1)⟩,⟨(R u26 Z1236 26),(R (R Z5063 u84 84) u100 100),(R Z7787 u108 108),(R u26 Z1236 26)⟩,⟨Z2149,(R Z5466 u100 100),Z2149,Z2149⟩,⟨(R Z2911 u88 88),(R Z6350 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z529 15),Z3927,Z7433,(R u15 Z529 15)⟩,⟨Z1464,Z5187,Z1464,Z1464⟩,⟨Z2343,(R Z5715 u100 100),Z2343,Z2343⟩,⟨Z3108,Z6494,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4278 u38 38) u102 102),(R Z7538 u88 88),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5275 u84 84) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),(R Z6676 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z1065,(R (R (R Z4556 u38 38) u100 100) u102 102),Z7651,Z1065⟩,⟨(R Z1920 u102 102),Z5362,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2727 113),Z6100,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3488,Z7026,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z247,Z3758,Z7321,Z247⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5087,(R Z7836 u108 108),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2181,Z5505,Z2181,Z2181⟩,⟨(R u26 Z2972 26),(R (R Z6384 u88 88) u108 108),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z621 15),Z4160,Z7472,(R u15 Z621 15)⟩,⟨Z1495,(R Z5210 u84 84),Z1495,Z1495⟩,⟨Z2377,Z5736,Z2377,Z2377⟩,⟨(R u63 Z3140 63),Z6540,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4332 u100 100),(R (R Z7559 u88 88) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5292 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),Z6895,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u18 Z1087 18),(R (R Z4596 u38 38) u102 102),Z7691,(R u18 Z1087 18)⟩,⟨Z2028,(R Z5379 u100 100),Z2028,Z2028⟩,⟨Z2790,Z6140,Z2790,Z2790⟩,⟨Z3545,(R Z7088 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),Z3813,Z7352,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1366,Z5145,Z1366,Z1366⟩,⟨Z2230,(R (R Z5621 u38 38) u102 102),Z2230,Z2230⟩,⟨(R Z3014 u90 90),Z6420,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z688,(R Z4206 u84 84),(R Z7501 u88 88),Z688⟩,⟨(R u26 Z1512 26),(R Z5240 u84 84),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5761 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3199,(R Z6582 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R Z939 u17 17),Z4448,(R Z7583 u108 108),(R Z939 u17 17)⟩,⟨Z1770,(R Z5309 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2610 49),Z5853,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),(R Z6952 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z1128 u82 82) u88 88),Z4644,(R Z7723 u108 108),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2095,Z5397,Z2095,Z2095⟩,⟨(R u127 Z2840 127),Z6242,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,Z7112,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,Z7146,(R u65 Z29 65)⟩,⟨Z1186,Z4710,(R Z7760 u108 108),Z1186⟩,⟨Z2137,Z5439,Z2137,Z2137⟩,⟨Z2886,Z6310,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z450 65),Z3874,(R Z7407 u88 88),(R u65 Z450 65)⟩,⟨(R u26 Z1405 26),Z5168,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2303,(R (R Z5676 u38 38) u102 102),Z2303,Z2303⟩,⟨Z3086,Z6466,Z3086,Z3086⟩⟩,⟨⟨(R Z719 u80 80),(R Z4248 u84 84),(R Z7522 u88 88),(R Z719 u80 80)⟩,⟨(R Z1548 u90 90),(R Z5262 u84 84),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z5786 u100 100),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3224,Z6640,Z3224,Z3224⟩⟩,⟨⟨Z1023,(R Z4516 u100 100),Z7631,Z1023⟩,⟨Z1832,Z5345,Z1832,Z1832⟩,⟨Z2678,Z6058,Z2678,Z2678⟩,⟨Z3380,Z6989,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3697,Z7305,(R u1 Z201 1)⟩,⟨Z1274,(R Z5070 u84 84),Z7795,Z1274⟩,⟨Z2153,(R Z5471 u100 100),Z2153,Z2153⟩,⟨(R u49 Z2932 49),(R Z6358 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4126,Z7437,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1470,(R Z5196 u84 84),Z1470,Z1470⟩,⟨Z2348,(R (R Z5719 u38 38) u102 102),Z2348,Z2348⟩,⟨(R Z3118 u108 108),Z6512,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z749 79),Z4288,(R Z7545 u88 88),(R u79 Z749 79)⟩,⟨Z1628,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1628,Z1628⟩,⟨(R u113 Z2534 113),(R (R Z5802 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),(R Z6684 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z1072,(R Z4566 u100 100),Z7661,Z1072⟩,⟨Z1978,Z5366,Z1978,Z1978⟩,⟨(R u113 Z2738 113),Z6112,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3496,Z7034,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3762,Z7331,(R (R Z271 u8 8) u38 38)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z5118 u38 38) u102 102),(R Z7846 u108 108),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2185 u108 108),Z5601,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u26 Z2983 26),(R Z6392 u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z645 79),Z4176,(R Z7481 u108 108),(R u79 Z645 79)⟩,⟨Z1500,(R Z5214 u84 84),Z1500,Z1500⟩,⟨Z2384,Z5748,Z2384,Z2384⟩,⟨(R u127 Z3154 127),(R Z6552 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u18 Z877 18),Z4348,(R Z7564 u88 88),(R u18 Z877 18)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5297 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5818,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3267 63),Z6934,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u18 Z1093 18),(R (R Z4606 u38 38) u102 102),Z7695,(R u18 Z1093 18)⟩,⟨Z2036,(R (R Z5383 u38 38) u102 102),Z2036,Z2036⟩,⟨(R Z2800 u102 102),Z6148,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3564,(R Z7093 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z3828,Z7380,(R u72 (R u68 Z380 68) 72)⟩,⟨Z1375,(R Z5149 u100 100),Z1375,Z1375⟩,⟨(R Z2240 u108 108),Z5635,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,(R Z6430 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z692,(R (R Z4216 u84 84) u100 100),(R Z7505 u88 88),Z692⟩,⟨Z1516,(R Z5245 u84 84),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5769 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3208,Z6590,Z3208,Z3208⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4456,Z7588,(R (R Z964 u67 67) u84 84)⟩,⟨Z1788,Z5314,Z1788,Z1788⟩,⟨(R u113 Z2624 113),Z5860,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3299 127),(R Z6957 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1141,Z4658,Z7729,Z1141⟩,⟨Z2108,Z5401,Z2108,Z2108⟩,⟨(R u127 Z2849 127),Z6252,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,Z7118,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3663,(R Z7158 u108 108),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1193,Z4720,Z7767,Z1193⟩,⟨Z2141,Z5456,Z2141,Z2141⟩,⟨Z2897,Z6328,Z2897,Z2897⟩⟩,⟨⟨(R u26 Z478 26),Z3879,Z7412,(R u26 Z478 26)⟩,⟨(R u76 Z1426 76),Z5176,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2327,Z5704,Z2327,Z2327⟩,⟨Z3093,(R Z6474 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z726 15),Z4256,(R Z7528 u88 88),(R u15 Z726 15)⟩,⟨(R Z1552 u90 90),(R Z5267 u84 84),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2515 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3228,(R Z6654 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R Z1048 u17 17),Z4526,Z7639,(R Z1048 u17 17)⟩,⟨Z1885,Z5351,Z1885,Z1885⟩,⟨(R (R Z2696 u84 84) u100 100),Z6068,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3420,(R Z6996 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3718,(R Z7310 u88 88),(R u65 Z226 65)⟩,⟨(R Z1283 u90 90),Z5075,(R Z7823 u108 108),(R Z1283 u90 90)⟩,⟨Z2167,(R (R Z5479 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u113 Z2947 113),(R Z6364 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4140,Z7446,(R u79 Z557 79)⟩,⟨Z1480,(R Z5200 u84 84),Z1480,Z1480⟩,⟨Z2354,(R (R Z5723 u38 38) u102 102),Z2354,Z2354⟩,⟨(R Z3122 u108 108),Z6522,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z753 79),Z4298,(R Z7550 u88 88),(R u79 Z753 79)⟩,⟨Z1645,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1645,Z1645⟩,⟨(R u113 Z2538 113),(R (R Z5806 u38 38) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3255 127),Z6696,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u18 Z1077 18),(R Z4578 u100 100),Z7677,(R u18 Z1077 18)⟩,⟨Z2002,Z5371,Z2002,Z2002⟩,⟨Z2750,Z6120,Z2750,Z2750⟩,⟨Z3510,Z7071,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),Z3767,Z7336,(R u72 Z276 72)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5129 u38 38) u102 102),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2191,(R (R (R Z5608 u38 38) u100 100) u102 102),Z2191,Z2191⟩,⟨Z2994,(R Z6400 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z656 79),Z4188,(R Z7490 u88 88),(R u79 Z656 79)⟩,⟨Z1504,(R Z5219 u84 84),Z1504,Z1504⟩,⟨Z2393,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2393,Z2393⟩,⟨(R u127 Z3165 127),Z6562,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z4422,Z7568,(R u18 (R Z887 u17 17) 18)⟩,⟨(R Z1735 u38 38),(R Z5301 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2572 113),Z5839,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),Z6939,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z1110,(R (R Z4614 u38 38) u102 102),Z7702,Z1110⟩,⟨(R (R Z2053 u8 8) u38 38),(R (R Z5387 u38 38) u102 102),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R Z2804 u102 102),Z6156,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3575,Z7098,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3832,(R Z7391 u108 108),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1388,(R Z5153 u100 100),Z1388,Z1388⟩,⟨Z2245,Z5648,Z2245,Z2245⟩,⟨(R u127 Z3045 127),Z6440,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z697,(R Z4224 u84 84),(R Z7509 u88 88),Z697⟩,⟨Z1520,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1520,Z1520⟩,⟨Z2454,(R Z5773 u100 100),Z2454,Z2454⟩,⟨Z3212,Z6598,Z3212,Z3212⟩⟩,⟨⟨(R Z969 u67 67),Z4470,Z7598,(R Z969 u67 67)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5318 u38 38) u102 102),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u113 Z2635 113),Z5890,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,Z6971,Z3318,Z3318⟩⟩,⟨⟨Z1155,Z4668,(R Z7736 u108 108),Z1155⟩,⟨Z2116,Z5406,Z2116,Z2116⟩,⟨Z2859,Z6272,Z2859,Z2859⟩,⟨Z3632,Z7125,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7132 u108 108),(R u1 Z4 1)⟩,⟨(R Z1176 u88 88),Z4684,Z7751,(R Z1176 u88 88)⟩,⟨Z2128,Z5412,Z2128,Z2128⟩,⟨Z2878,Z6290,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R Z7399 u88 88),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5158 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2254,Z5661,Z2254,Z2254⟩,⟨(R u127 Z3057 127),Z6450,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z706,(R Z4234 u84 84),(R Z7514 u88 88),Z706⟩,⟨Z1535,(R Z5255 u84 84),Z1535,Z1535⟩,⟨Z2476,(R Z5778 u100 100),Z2476,Z2476⟩,⟨Z3217,(R Z6612 u108 108),Z3217,Z3217⟩⟩,⟨⟨Z977,Z4492,Z7622,Z977⟩,⟨Z1820,Z5324,Z1820,Z1820⟩,⟨Z2665,Z6040,Z2665,Z2665⟩,⟨Z3326,Z6981,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R Z7164 u108 108),(R u1 Z44 1)⟩,⟨(R Z1207 u8 8),(R Z5060 u84 84),Z7779,(R Z1207 u8 8)⟩,⟨Z2146,Z5462,Z2146,Z2146⟩,⟨(R Z2908 u88 88),Z6340,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z3884,Z7428,(R (R Z510 u66 66) u90 90)⟩,⟨Z1447,Z5184,Z1447,Z1447⟩,⟨Z2339,(R Z5712 u100 100),Z2339,Z2339⟩,⟨Z3099,Z6488,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z732 15),Z4272,(R Z7535 u88 88),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5272 u84 84) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z5795 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),Z6668,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z1059,Z4546,Z7646,Z1059⟩,⟨Z1912,Z5359,Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z6088,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,Z7008,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3735,(R Z7318 u88 88),(R u65 Z238 65)⟩,⟨(R u26 Z1291 26),Z5083,(R Z7833 u108 108),(R u26 Z1291 26)⟩,⟨Z2172,Z5495,Z2172,Z2172⟩,⟨(R u113 Z2958 113),(R Z6374 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z618,(R Z4152 u100 100),Z7460,Z618⟩,⟨Z1492,(R Z5206 u84 84),Z1492,Z1492⟩,⟨Z2364,Z5732,Z2364,Z2364⟩,⟨(R u63 Z3128 63),Z6534,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4310,(R Z7556 u88 88),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5289 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R (R Z5811 u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),(R Z6887 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u18 Z1082 18),(R (R Z4590 u38 38) u102 102),Z7684,(R u18 Z1082 18)⟩,⟨Z2024,(R Z5376 u100 100),Z2024,Z2024⟩,⟨Z2781,Z6130,Z2781,Z2781⟩,⟨Z3536,(R Z7084 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z3799,Z7349,(R u15 Z320 15)⟩,⟨Z1343,(R (R Z5139 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2210,(R Z5615 u100 100),Z2210,Z2210⟩,⟨Z3008,Z6410,Z3008,Z3008⟩⟩,⟨⟨Z669,(R Z4202 u84 84),(R Z7497 u88 88),Z669⟩,⟨Z1509,(R (R Z5237 u84 84) u100 100),Z1509,Z1509⟩,⟨(R Z2399 u102 102),(R (R (R Z5758 u38 38) u100 100) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3195,Z6572,Z3195,Z3195⟩⟩,⟨⟨Z935,(R (R Z4436 u38 38) u102 102),Z7577,Z935⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),(R Z5306 u84 84),(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨(R u49 Z2597 49),Z5848,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),(R Z6947 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z4628,Z7716,(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5394,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z2826 63),Z6166,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3593,Z7106,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7137,(R u1 Z12 1)⟩,⟨Z1181,Z4696,Z7757,Z1181⟩,⟨Z2134,Z5416,Z2134,Z2134⟩,⟨Z2883,Z6300,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R Z7403 u88 88),(R u65 Z446 65)⟩,⟨Z1399,(R (R Z5162 u38 38) u102 102),Z1399,Z1399⟩,⟨Z2295,(R Z5671 u100 100),Z2295,Z2295⟩,⟨Z3068,Z6458,Z3068,Z3068⟩⟩,⟨⟨Z716,(R Z4242 u84 84),(R Z7519 u88 88),Z716⟩,⟨Z1542,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1542,Z1542⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5783 u100 100),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3221,Z6628,Z3221,Z3221⟩⟩,⟨⟨(R u18 Z985 18),Z4508,(R Z7626 u108 108),(R u18 Z985 18)⟩,⟨Z1826,Z5341,Z1826,Z1826⟩,⟨Z2669,Z6052,Z2669,Z2669⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,Z7169,(R u1 Z104 1)⟩,⟨(R u26 Z1241 26),(R (R (R Z5064 u38 38) u84 84) u102 102),(R Z7788 u108 108),(R u26 Z1241 26)⟩,⟨Z2150,(R Z5467 u100 100),Z2150,Z2150⟩,⟨Z2912,(R Z6352 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3939 u38 38) u102 102),Z7434,(R u15 Z531 15)⟩,⟨Z1465,Z5190,Z1465,Z1465⟩,⟨Z2344,(R Z5716 u100 100),Z2344,Z2344⟩,⟨Z3110,Z6496,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4280 u38 38) u102 102),(R (R Z7541 u88 88) u108 108),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5276 u84 84) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R (R Z5799 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),(R Z6678 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z1069,(R Z4560 u100 100),Z7652,Z1069⟩,⟨(R Z1922 u102 102),(R Z5363 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2731 113),Z6106,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3489,(R Z7027 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3759,Z7325,(R Z268 u8 8)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5091,Z7839,(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2182,Z5506,Z2182,Z2182⟩,⟨Z2977,(R Z6386 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z622 15),Z4164,Z7478,(R u15 Z622 15)⟩,⟨Z1496,(R Z5211 u84 84),Z1496,Z1496⟩,⟨Z2378,Z5741,Z2378,Z2378⟩,⟨(R u127 Z3151 127),Z6544,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4334 u38 38) u102 102),(R (R Z7560 u88 88) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5294 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5815 u38 38) u102 102),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3264,(R Z6918 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u18 Z1088 18),(R (R Z4598 u38 38) u102 102),(R Z7692 u108 108),(R u18 Z1088 18)⟩,⟨Z2029,(R Z5380 u100 100),Z2029,Z2029⟩,⟨Z2792,Z6142,Z2792,Z2792⟩,⟨Z3546,(R (R Z7090 u88 88) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z3817,Z7359,(R u79 Z340 79)⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨(R Z2236 u108 108),(R (R Z5624 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3015 u90 90),Z6422,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z689,(R Z4210 u84 84),(R Z7502 u88 88),Z689⟩,⟨(R u26 Z1513 26),(R Z5241 u84 84),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5762 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,(R Z6584 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R Z940 u17 17),Z4450,Z7585,(R Z940 u17 17)⟩,⟨Z1771,(R Z5310 u84 84),Z1771,Z1771⟩,⟨(R u113 Z2621 113),Z5855,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3296 127),(R (R Z6954 u88 88) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z1129,Z4652,(R Z7724 u108 108),Z1129⟩,⟨Z2096,Z5398,Z2096,Z2096⟩,⟨(R u127 Z2841 127),Z6244,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3614,(R Z7113 u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R Z7147 u108 108),(R u65 Z30 65)⟩,⟨Z1187,Z4712,(R Z7761 u108 108),Z1187⟩,⟨Z2138,Z5450,Z2138,Z2138⟩,⟨Z2888,Z6312,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R Z7408 u88 88),(R u65 Z452 65)⟩,⟨(R u26 Z1407 26),Z5169,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2304,(R (R Z5677 u38 38) u102 102),Z2304,Z2304⟩,⟨Z3087,Z6468,Z3087,Z3087⟩⟩,⟨⟨(R Z720 u80 80),(R Z4250 u84 84),(R Z7524 u88 88),(R Z720 u80 80)⟩,⟨(R Z1549 u90 90),(R Z5264 u84 84),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2509 49),(R Z5787 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3225,Z6644,Z3225,Z3225⟩⟩,⟨⟨Z1025,(R (R Z4518 u38 38) u102 102),Z7633,Z1025⟩,⟨Z1835,Z5348,Z1835,Z1835⟩,⟨Z2684,Z6060,Z2684,Z2684⟩,⟨Z3412,Z6990,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3701,(R Z7307 u88 88),(R u1 Z213 1)⟩,⟨Z1277,(R Z5071 u84 84),Z7807,Z1277⟩,⟨Z2154,(R (R Z5476 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u113 Z2940 113),(R Z6359 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4128,(R Z7439 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1471,(R Z5197 u84 84),Z1471,Z1471⟩,⟨Z2349,(R (R Z5720 u38 38) u102 102),Z2349,Z2349⟩,⟨Z3119,(R Z6514 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z750 79),Z4290,(R (R Z7547 u88 88) u108 108),(R u79 Z750 79)⟩,⟨Z1629,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2535 113),(R (R Z5803 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),(R Z6686 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1074,(R Z4568 u100 100),(R Z7662 u108 108),Z1074⟩,⟨Z1989,Z5367,Z1989,Z1989⟩,⟨(R u113 Z2739 113),(R Z6114 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,(R Z7054 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3763,Z7332,(R Z272 u38 38)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5124,(R Z7847 u108 108),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R Z2186 u108 108),Z5602,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u26 Z2984 26),(R Z6394 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z646 79),Z4178,(R Z7482 u108 108),(R u79 Z646 79)⟩,⟨(R u26 Z1501 26),(R Z5215 u84 84),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2386,Z5749,Z2386,Z2386⟩,⟨(R u127 Z3162 127),Z6556,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u26 (R u18 Z878 18) 26),Z4354,(R Z7565 u88 88),(R u26 (R u18 Z878 18) 26)⟩,⟨Z1712,(R Z5298 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2568 113),Z5819,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3268 63),Z6935,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u18 Z1094 18),(R (R Z4608 u38 38) u102 102),Z7696,(R u18 Z1094 18)⟩,⟨Z2038,(R (R Z5384 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2801,(R Z6150 u108 108),Z2801,Z2801⟩,⟨Z3566,(R Z7094 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u72 Z383 72),Z3829,Z7385,(R u72 Z383 72)⟩,⟨Z1376,(R Z5150 u100 100),Z1376,Z1376⟩,⟨Z2241,Z5636,Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R Z6432 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z694,(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z7506 u88 88),Z694⟩,⟨(R u26 Z1517 26),(R Z5246 u84 84),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5770 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3209,Z6592,Z3209,Z3209⟩⟩,⟨⟨(R Z965 u84 84),Z4458,Z7590,(R Z965 u84 84)⟩,⟨Z1789,Z5315,Z1789,Z1789⟩,⟨(R u113 Z2632 113),Z5862,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3300 127),Z6959,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z1142,Z4660,Z7730,Z1142⟩,⟨Z2110,Z5402,Z2110,Z2110⟩,⟨(R u127 Z2850 127),Z6256,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,Z7121,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3665,Z7159,(R u1 Z40 1)⟩,⟨Z1195,Z4724,Z7768,Z1195⟩,⟨Z2142,Z5457,Z2142,Z2142⟩,⟨Z2899,(R Z6330 u108 108),Z2899,Z2899⟩⟩,⟨⟨(R Z481 u12 12),Z3880,(R Z7418 u108 108),(R Z481 u12 12)⟩,⟨Z1427,Z5178,Z1427,Z1427⟩,⟨Z2328,(R (R (R Z5708 u38 38) u100 100) u102 102),Z2328,Z2328⟩,⟨Z3094,(R Z6476 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z727 15),Z4262,(R Z7529 u88 88),(R u15 Z727 15)⟩,⟨Z1553,(R (R (R (R Z5268 u38 38) u84 84) u100 100) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2518 49),(R (R Z5791 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3229,(R Z6656 u108 108),Z3229,Z3229⟩⟩,⟨⟨Z1051,Z4530,Z7640,Z1051⟩,⟨Z1886,Z5352,Z1886,Z1886⟩,⟨(R (R Z2697 u84 84) u100 100),Z6072,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3424,Z6998,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3719,(R Z7313 u88 88),(R u65 Z227 65)⟩,⟨(R Z1285 u90 90),Z5076,(R Z7824 u108 108),(R Z1285 u90 90)⟩,⟨Z2168,Z5485,Z2168,Z2168⟩,⟨(R u113 Z2952 113),(R Z6366 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4142,Z7451,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1481,(R Z5201 u84 84),Z1481,Z1481⟩,⟨Z2355,(R (R Z5724 u38 38) u102 102),Z2355,Z2355⟩,⟨(R Z3123 u108 108),Z6524,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z754 79),Z4300,(R Z7551 u88 88),(R u79 Z754 79)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5284 u38 38) u84 84) u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2539 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3256 127),Z6700,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z1078,(R Z4580 u100 100),(R Z7678 u108 108),Z1078⟩,⟨Z2004,Z5372,Z2004,Z2004⟩,⟨Z2753,Z6122,Z2753,Z2753⟩,⟨Z3517,Z7073,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z281,Z3773,(R Z7338 u108 108),Z281⟩,⟨(R u26 Z1307 26),Z5134,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2192,(R Z5610 u100 100),Z2192,Z2192⟩,⟨Z2997,Z6402,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z657 79),(R Z4190 u84 84),(R Z7491 u88 88),(R u79 Z657 79)⟩,⟨(R u26 Z1505 26),(R Z5220 u84 84),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2395 u102 102),(R (R (R Z5754 u38 38) u100 100) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3166 127),Z6564,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z917,Z4426,Z7569,Z917⟩,⟨Z1736,(R Z5302 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2573 113),Z5841,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3272 63),(R Z6941 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z1111,(R (R Z4616 u38 38) u102 102),Z7703,Z1111⟩,⟨Z2064,(R (R Z5388 u38 38) u102 102),Z2064,Z2064⟩,⟨(R Z2805 u102 102),Z6158,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3578,Z7100,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z406,Z3842,Z7392,Z406⟩,⟨Z1389,(R Z5154 u100 100),Z1389,Z1389⟩,⟨Z2247,(R Z5653 u100 100),Z2247,Z2247⟩,⟨(R u127 Z3049 127),Z6442,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z702,(R Z4226 u84 84),(R Z7510 u88 88),Z702⟩,⟨Z1528,(R Z5250 u84 84),Z1528,Z1528⟩,⟨Z2465,(R Z5774 u100 100),Z2465,Z2465⟩,⟨Z3213,Z6600,Z3213,Z3213⟩⟩,⟨⟨(R u18 Z971 18),(R Z4476 u100 100),(R Z7600 u108 108),(R u18 Z971 18)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5319,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u113 Z2636 113),Z5914,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,Z6973,Z3320,Z3320⟩⟩,⟨⟨Z1167,Z4672,Z7738,Z1167⟩,⟨Z2119,Z5407,Z2119,Z2119⟩,⟨Z2860,(R Z6276 u108 108),Z2860,Z2860⟩,⟨Z3633,Z7126,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7133,(R u1 Z5 1)⟩,⟨(R Z1177 u88 88),Z4686,Z7753,(R Z1177 u88 88)⟩,⟨Z2130,Z5413,Z2130,Z2130⟩,⟨Z2880,Z6292,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R Z7400 u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1395 26),(R (R Z5159 u38 38) u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2256,Z5662,Z2256,Z2256⟩,⟨(R u127 Z3061 127),Z6452,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z707,(R Z4236 u84 84),(R Z7515 u88 88),Z707⟩,⟨Z1536,(R Z5256 u84 84),Z1536,Z1536⟩,⟨Z2477,(R Z5779 u100 100),Z2477,Z2477⟩,⟨Z3218,Z6616,Z3218,Z3218⟩⟩,⟨⟨Z979,Z4498,(R Z7623 u108 108),Z979⟩,⟨Z1821,Z5325,Z1821,Z1821⟩,⟨Z2666,(R Z6046 u88 88),Z2666,Z2666⟩,⟨Z3327,Z6982,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3683,(R Z7165 u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1208 u8 8),(R Z5061 u84 84),Z7781,(R Z1208 u8 8)⟩,⟨Z2147,Z5463,Z2147,Z2147⟩,⟨(R Z2909 u88 88),Z6344,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z512,Z3885,(R Z7429 u108 108),Z512⟩,⟨Z1452,Z5185,Z1452,Z1452⟩,⟨Z2340,(R Z5713 u100 100),Z2340,Z2340⟩,⟨Z3101,Z6490,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z734 15),(R Z4274 u100 100),(R Z7536 u88 88),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5273 u84 84) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R (R Z5796 u38 38) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z6672,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z1063,Z4550,(R Z7647 u108 108),Z1063⟩,⟨(R Z1918 u102 102),Z5360,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2713 49),Z6092,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3465,(R Z7017 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3739,(R Z7319 u88 88),(R u65 Z239 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5084,(R Z7834 u108 108),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2179,Z5503,Z2179,Z2179⟩,⟨Z2961,(R Z6380 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4154 u38 38) u102 102),(R Z7469 u108 108),(R u15 Z619 15)⟩,⟨Z1493,(R Z5207 u84 84),Z1493,Z1493⟩,⟨Z2367,Z5734,Z2367,Z2367⟩,⟨(R u63 Z3137 63),Z6536,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4324,(R (R Z7557 u88 88) u108 108),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),Z6890,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u18 Z1083 18),(R (R Z4592 u38 38) u102 102),Z7688,(R u18 Z1083 18)⟩,⟨Z2025,(R Z5377 u100 100),Z2025,Z2025⟩,⟨Z2783,Z6132,Z2783,Z2783⟩,⟨Z3538,(R Z7085 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z3800,Z7350,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1363,Z5143,Z1363,Z1363⟩,⟨Z2212,(R (R Z5617 u38 38) u102 102),Z2212,Z2212⟩,⟨Z3012,Z6412,Z3012,Z3012⟩⟩,⟨⟨Z671,(R Z4203 u84 84),(R Z7498 u88 88),Z671⟩,⟨Z1510,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1510,Z1510⟩,⟨(R Z2400 u102 102),(R (R (R Z5759 u38 38) u100 100) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3196,Z6576,Z3196,Z3196⟩⟩,⟨⟨Z936,Z4440,Z7578,Z936⟩,⟨(R (R Z1763 u66 66) u102 102),(R Z5307 u84 84),(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u49 Z2598 49),Z5850,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3293 127),(R Z6948 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z1125 u82 82) u88 88),Z4634,Z7717,(R (R Z1125 u82 82) u88 88)⟩,⟨Z2083,Z5395,Z2083,Z2083⟩,⟨(R u127 Z2834 127),Z6168,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3595,Z7107,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3649,(R Z7140 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨Z1183,Z4704,Z7758,Z1183⟩,⟨Z2135,Z5417,Z2135,Z2135⟩,⟨Z2884,Z6304,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R Z7404 u88 88),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z5163 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2300,(R (R Z5672 u38 38) u102 102),Z2300,Z2300⟩,⟨Z3071,Z6460,Z3071,Z3071⟩⟩,⟨⟨Z717,(R Z4244 u84 84),(R Z7520 u88 88),Z717⟩,⟨Z1546,(R Z5260 u84 84),Z1546,Z1546⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5784 u100 100),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3222,Z6632,Z3222,Z3222⟩⟩,⟨⟨Z988,Z4510,Z7627,Z988⟩,⟨Z1829,(R Z5342 u100 100),Z1829,Z1829⟩,⟨Z2670,Z6054,Z2670,Z2670⟩,⟨Z3376,Z6986,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z194,Z3690,Z7171,Z194⟩,⟨(R u26 Z1242 26),(R Z5067 u84 84),Z7793,(R u26 Z1242 26)⟩,⟨Z2151,(R Z5469 u100 100),Z2151,Z2151⟩,⟨(R u49 Z2920 49),(R Z6354 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4122 u84 84),Z7435,(R Z536 u12 12)⟩,⟨Z1468,(R Z5193 u84 84),Z1468,Z1468⟩,⟨Z2345,(R (R Z5717 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3112,Z6500,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z747 79),Z4282,(R Z7542 u88 88),(R u79 Z747 79)⟩,⟨Z1606,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R (R Z5800 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),(R Z6680 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z1070,(R Z4562 u100 100),(R Z7655 u108 108),Z1070⟩,⟨Z1923,(R (R Z5364 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z6108,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3491,(R Z7028 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3760,Z7328,(R (R Z269 u8 8) u38 38)⟩,⟨(R u26 Z1298 26),(R (R Z5093 u38 38) u102 102),(R Z7843 u108 108),(R u26 Z1298 26)⟩,⟨(R Z2183 u108 108),(R Z5598 u100 100),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u26 Z2978 26),(R Z6388 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z630 15),Z4168,(R Z7479 u108 108),(R u15 Z630 15)⟩,⟨Z1497,(R (R Z5212 u84 84) u100 100),Z1497,Z1497⟩,⟨Z2380,Z5742,Z2380,Z2380⟩,⟨(R u127 Z3152 127),Z6546,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R (R Z4336 u38 38) u102 102),(R Z7561 u88 88),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5295 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3265 63),Z6930,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u18 Z1089 18),(R (R Z4600 u38 38) u102 102),Z7693,(R u18 Z1089 18)⟩,⟨Z2030,(R Z5381 u100 100),Z2030,Z2030⟩,⟨Z2794,Z6144,Z2794,Z2794⟩,⟨Z3547,(R Z7091 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),Z3823,Z7367,(R u79 Z341 79)⟩,⟨Z1370,Z5147,Z1370,Z1370⟩,⟨(R Z2237 u108 108),Z5625,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3016 u90 90),Z6424,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z690,(R Z4212 u84 84),(R Z7503 u88 88),Z690⟩,⟨Z1514,(R Z5243 u84 84),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5766 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,Z6586,Z3201,Z3201⟩⟩,⟨⟨(R Z941 u17 17),Z4452,Z7586,(R Z941 u17 17)⟩,⟨Z1774,(R Z5311 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2622 113),Z5857,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3297 127),(R Z6955 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z1130,Z4654,(R Z7725 u108 108),Z1130⟩,⟨Z2104,Z5399,Z2104,Z2104⟩,⟨(R u127 Z2846 127),Z6246,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3615,Z7115,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,(R Z7153 u108 108),(R u65 Z31 65)⟩,⟨Z1189,Z4714,(R Z7762 u108 108),Z1189⟩,⟨Z2139,(R Z5454 u100 100),Z2139,Z2139⟩,⟨Z2891,Z6316,Z2891,Z2891⟩⟩,⟨⟨Z455,Z3876,(R Z7409 u88 88),Z455⟩,⟨(R u26 Z1409 26),Z5170,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2318,(R (R Z5679 u38 38) u102 102),Z2318,Z2318⟩,⟨Z3091,Z6470,Z3091,Z3091⟩⟩,⟨⟨(R Z721 u80 80),(R Z4252 u84 84),(R (R Z7526 u88 88) u108 108),(R Z721 u80 80)⟩,⟨Z1550,(R Z5265 u84 84),Z1550,Z1550⟩,⟨(R u49 Z2510 49),(R Z5788 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3226,Z6648,Z3226,Z3226⟩⟩,⟨⟨(R Z1045 u17 17),(R (R Z4520 u38 38) u102 102),Z7634,(R Z1045 u17 17)⟩,⟨(R Z1843 u4 4),Z5349,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R Z2694 u100 100),Z6062,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3415,Z6991,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3703,(R Z7308 u88 88),(R u65 Z221 65)⟩,⟨Z1280,(R Z5072 u84 84),(R Z7808 u108 108),Z1280⟩,⟨Z2155,(R (R Z5477 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u113 Z2943 113),(R Z6360 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4132,Z7441,(R u79 Z550 79)⟩,⟨Z1478,(R (R Z5198 u84 84) u100 100),Z1478,Z1478⟩,⟨Z2351,(R (R Z5721 u38 38) u102 102),Z2351,Z2351⟩,⟨(R Z3120 u108 108),(R Z6516 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z751 79),Z4292,(R Z7548 u88 88),(R u79 Z751 79)⟩,⟨Z1630,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1630,Z1630⟩,⟨(R u113 Z2536 113),(R (R Z5804 u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),(R Z6688 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z1075,(R Z4574 u100 100),(R Z7668 u108 108),Z1075⟩,⟨Z1990,Z5369,Z1990,Z1990⟩,⟨(R u113 Z2744 113),(R Z6116 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3500,Z7057,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u38 38),Z3764,Z7333,(R (R Z273 u8 8) u38 38)⟩,⟨(R u26 Z1304 26),Z5127,Z7850,(R u26 Z1304 26)⟩,⟨Z2187,Z5606,Z2187,Z2187⟩,⟨Z2986,(R Z6396 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z647 79),Z4184,Z7486,(R u79 Z647 79)⟩,⟨Z1502,(R Z5216 u84 84),Z1502,Z1502⟩,⟨Z2387,Z5750,Z2387,Z2387⟩,⟨(R u127 Z3163 127),Z6558,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 (R u18 Z881 18) 26),Z4356,(R Z7566 u88 88),(R u26 (R u18 Z881 18) 26)⟩,⟨(R Z1733 u38 38),(R Z5299 u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2569 113),Z5820,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),Z6936,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u18 Z1095 18),(R (R Z4610 u38 38) u102 102),Z7698,(R u18 Z1095 18)⟩,⟨Z2047,(R (R Z5385 u38 38) u102 102),Z2047,Z2047⟩,⟨(R Z2802 u102 102),(R Z6152 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3572,Z7096,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z3830,(R Z7388 u108 108),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1381,(R Z5151 u100 100),Z1381,Z1381⟩,⟨Z2243,Z5645,Z2243,Z2243⟩,⟨(R u63 Z3025 63),Z6436,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z695,(R (R (R Z4220 u38 38) u84 84) u102 102),(R (R Z7507 u88 88) u108 108),Z695⟩,⟨(R u26 Z1518 26),(R Z5247 u84 84),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5771 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3210,Z6594,Z3210,Z3210⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4466,(R Z7592 u108 108),(R (R Z966 u67 67) u84 84)⟩,⟨Z1808,Z5316,Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z5869,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3316,Z6960,Z3316,Z3316⟩⟩,⟨⟨Z1153,Z4664,Z7731,Z1153⟩,⟨Z2112,Z5404,Z2112,Z2112⟩,⟨(R u127 Z2852 127),Z6260,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,Z7122,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3666,Z7161,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1197,Z4732,(R Z7771 u108 108),Z1197⟩,⟨Z2143,Z5458,Z2143,Z2143⟩,⟨Z2902,(R Z6332 u108 108),Z2902,Z2902⟩⟩,⟨⟨(R u76 Z486 76),Z3881,Z7421,(R u76 Z486 76)⟩,⟨(R u76 Z1430 76),Z5179,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2330,(R Z5709 u100 100),Z2330,Z2330⟩,⟨Z3095,Z6480,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z728 15),Z4264,(R Z7530 u88 88),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5269 u84 84) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z5792 u38 38) u102 102),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3232 63),Z6658,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z1052,Z4538,Z7641,Z1052⟩,⟨(R Z1894 u38 38),(R Z5353 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6080,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3452,(R Z7004 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3722,(R (R Z7315 u88 88) u108 108),(R u65 Z232 65)⟩,⟨(R Z1286 u90 90),(R Z5078 u100 100),(R Z7825 u108 108),(R Z1286 u90 90)⟩,⟨Z2169,Z5486,Z2169,Z2169⟩,⟨(R u113 Z2953 113),(R Z6368 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4144,Z7454,(R u76 (R u68 Z599 68) 76)⟩,⟨Z1482,(R Z5202 u84 84),Z1482,Z1482⟩,⟨Z2358,Z5728,Z2358,Z2358⟩,⟨Z3124,Z6526,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z755 79),Z4302,(R (R Z7552 u88 88) u108 108),(R u79 Z755 79)⟩,⟨(R Z1655 u80 80),(R Z5285 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2540 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),Z6704,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z1079,(R Z4582 u100 100),(R Z7679 u108 108),Z1079⟩,⟨Z2007,(R (R (R Z5373 u38 38) u100 100) u102 102),Z2007,Z2007⟩,⟨Z2768,Z6124,Z2768,Z2768⟩,⟨Z3519,Z7076,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3793,Z7340,(R u72 Z287 72)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5136,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2197,(R Z5611 u100 100),Z2197,Z2197⟩,⟨Z3002,Z6404,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z658 79),(R Z4192 u84 84),(R Z7492 u88 88),(R u79 Z658 79)⟩,⟨(R u26 Z1506 26),(R Z5221 u84 84),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2396 u102 102),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3175,Z6566,Z3175,Z3175⟩⟩,⟨⟨Z922,(R Z4430 u100 100),Z7572,Z922⟩,⟨(R Z1737 u38 38),(R Z5303 u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2575 113),Z5843,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3273 63),Z6943,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z1112,(R (R Z4618 u38 38) u102 102),Z7706,Z1112⟩,⟨(R u72 Z2065 72),(R (R Z5389 u38 38) u102 102),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2806,Z6160,Z2806,Z2806⟩,⟨Z3579,Z7101,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),Z3847,Z7394,(R u1 Z414 1)⟩,⟨Z1390,(R Z5155 u100 100),Z1390,Z1390⟩,⟨Z2248,(R (R Z5654 u38 38) u102 102),Z2248,Z2248⟩,⟨(R u127 Z3050 127),Z6444,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z703,(R Z4228 u84 84),(R Z7511 u88 88),Z703⟩,⟨Z1529,(R Z5251 u84 84),Z1529,Z1529⟩,⟨Z2466,(R Z5775 u100 100),Z2466,Z2466⟩,⟨Z3214,Z6604,Z3214,Z3214⟩⟩,⟨⟨(R u18 Z972 18),(R (R Z4478 u38 38) u102 102),Z7604,(R u18 Z972 18)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5320,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2645,Z5922,Z2645,Z2645⟩,⟨Z3322,Z6976,Z3322,Z3322⟩⟩,⟨⟨Z1168,Z4676,Z7740,Z1168⟩,⟨Z2121,Z5408,Z2121,Z2121⟩,⟨Z2871,Z6280,Z2871,Z2871⟩,⟨Z3635,Z7127,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7135,(R u1 Z7 1)⟩,⟨(R Z1179 u88 88),Z4688,(R Z7754 u108 108),(R Z1179 u88 88)⟩,⟨Z2131,Z5414,Z2131,Z2131⟩,⟨Z2881,(R Z6294 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R Z7401 u88 88),(R u65 Z440 65)⟩,⟨(R u26 Z1396 26),(R (R Z5160 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2259,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2259,Z2259⟩,⟨(R u127 Z3062 127),Z6454,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z714,(R Z4238 u84 84),(R (R Z7517 u88 88) u108 108),Z714⟩,⟨Z1540,(R Z5257 u84 84),Z1540,Z1540⟩,⟨Z2478,(R Z5780 u100 100),Z2478,Z2478⟩,⟨Z3219,Z6620,Z3219,Z3219⟩⟩,⟨⟨(R u18 Z981 18),Z4500,(R Z7624 u108 108),(R u18 Z981 18)⟩,⟨Z1823,Z5326,Z1823,Z1823⟩,⟨Z2667,(R Z6048 u88 88),Z2667,Z2667⟩,⟨Z3372,Z6983,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R Z7166 u108 108),(R u1 Z100 1)⟩,⟨Z1235,(R Z5062 u84 84),(R Z7782 u108 108),Z1235⟩,⟨Z2148,(R (R (R Z5464 u38 38) u100 100) u102 102),Z2148,Z2148⟩,⟨(R Z2910 u88 88),Z6348,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z524 15),Z3886,Z7432,(R u15 Z524 15)⟩,⟨Z1456,Z5186,Z1456,Z1456⟩,⟨Z2342,(R Z5714 u100 100),Z2342,Z2342⟩,⟨Z3106,Z6492,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z735 15),(R Z4276 u100 100),(R Z7537 u88 88),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5274 u84 84) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),(R Z6674 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z1064,(R (R (R Z4554 u38 38) u100 100) u102 102),Z7649,Z1064⟩,⟨(R Z1919 u102 102),Z5361,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),Z6098,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3467,Z7020,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z244,Z3756,Z7320,Z244⟩,⟨(R u26 Z1294 26),Z5086,(R Z7835 u108 108),(R u26 Z1294 26)⟩,⟨Z2180,Z5504,Z2180,Z2180⟩,⟨Z2965,(R (R Z6382 u88 88) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4156 u38 38) u102 102),Z7471,(R u15 Z620 15)⟩,⟨Z1494,(R Z5209 u84 84),Z1494,Z1494⟩,⟨Z2375,Z5735,Z2375,Z2375⟩,⟨(R u63 Z3139 63),Z6538,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4326,(R (R Z7558 u88 88) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5291 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z5813 u38 38) u102 102),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3262 127),Z6892,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z1086,(R (R Z4594 u38 38) u102 102),Z7690,Z1086⟩,⟨Z2027,(R Z5378 u100 100),Z2027,Z2027⟩,⟨Z2788,Z6136,Z2788,Z2788⟩,⟨Z3539,(R Z7086 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z3810,Z7351,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1364,Z5144,Z1364,Z1364⟩,⟨Z2214,(R (R Z5620 u38 38) u102 102),Z2214,Z2214⟩,⟨(R Z3013 u90 90),Z6416,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z684,(R Z4204 u84 84),(R Z7500 u88 88),Z684⟩,⟨(R u26 Z1511 26),(R Z5239 u84 84),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2401,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2401,Z2401⟩,⟨Z3197,Z6580,Z3197,Z3197⟩⟩,⟨⟨Z937,Z4446,Z7581,Z937⟩,⟨Z1765,(R Z5308 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2609 49),Z5852,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3294 127),(R Z6949 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z1127 u82 82),Z4636,Z7721,(R Z1127 u82 82)⟩,⟨Z2084,Z5396,Z2084,Z2084⟩,⟨(R u127 Z2837 127),Z6236,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3596,Z7108,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,Z7144,(R u65 Z28 65)⟩,⟨Z1184,Z4708,(R Z7759 u108 108),Z1184⟩,⟨Z2136,(R (R Z5434 u38 38) u102 102),Z2136,Z2136⟩,⟨Z2885,Z6308,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R (R Z7406 u88 88) u108 108),(R u65 Z449 65)⟩,⟨Z1403,(R (R Z5164 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2301,(R (R Z5675 u38 38) u102 102),Z2301,Z2301⟩,⟨Z3085,Z6464,Z3085,Z3085⟩⟩,⟨⟨(R Z718 u80 80),(R Z4246 u84 84),(R Z7521 u88 88),(R Z718 u80 80)⟩,⟨(R Z1547 u90 90),(R Z5261 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2504 u80 80),(R Z5785 u100 100),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3223,(R Z6636 u108 108),Z3223,Z3223⟩⟩,⟨⟨(R Z995 u4 4),(R Z4514 u100 100),Z7629,(R Z995 u4 4)⟩,⟨Z1830,(R (R Z5343 u38 38) u102 102),Z1830,Z1830⟩,⟨Z2671,Z6056,Z2671,Z2671⟩,⟨Z3378,(R Z6987 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3691,(R Z7293 u88 88),(R u1 Z200 1)⟩,⟨Z1273,(R Z5069 u84 84),Z7794,Z1273⟩,⟨Z2152,(R Z5470 u100 100),Z2152,Z2152⟩,⟨(R u49 Z2921 49),(R Z6356 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4124 u84 84),Z7436,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1469,(R Z5195 u84 84),Z1469,Z1469⟩,⟨Z2347,(R (R Z5718 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3115,Z6504,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z748 79),Z4286,(R Z7544 u88 88),(R u79 Z748 79)⟩,⟨Z1627,(R (R (R Z5278 u38 38) u84 84) u102 102),Z1627,Z1627⟩,⟨(R u113 Z2533 113),(R (R Z5801 u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),(R Z6682 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z1071,(R Z4564 u100 100),Z7657,Z1071⟩,⟨Z1977,Z5365,Z1977,Z1977⟩,⟨(R u113 Z2733 113),Z6110,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3495,(R Z7029 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3761,Z7329,(R (R Z270 u8 8) u38 38)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5099,(R Z7845 u108 108),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R Z2184 u108 108),(R (R Z5599 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u26 Z2981 26),(R Z6390 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z634 15),Z4172,(R Z7480 u108 108),(R u15 Z634 15)⟩,⟨Z1499,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1499,Z1499⟩,⟨Z2381,Z5747,Z2381,Z2381⟩,⟨(R u127 Z3153 127),Z6548,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u18 Z876 18),Z4340,(R Z7563 u88 88),(R u18 Z876 18)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5296 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5817,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3266 63),(R Z6932 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z1092,(R (R Z4604 u38 38) u102 102),Z7694,Z1092⟩,⟨Z2035,(R (R Z5382 u38 38) u102 102),Z2035,Z2035⟩,⟨Z2797,Z6146,Z2797,Z2797⟩,⟨Z3563,(R Z7092 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z3826,(R Z7378 u108 108),(R u79 Z346 79)⟩,⟨Z1371,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1371,Z1371⟩,⟨(R Z2238 u108 108),Z5634,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3017 u90 90),Z6428,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z691,(R (R Z4214 u84 84) u100 100),(R Z7504 u88 88),Z691⟩,⟨Z1515,(R Z5244 u84 84),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5768 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3203,Z6588,Z3203,Z3203⟩⟩,⟨⟨Z961,Z4454,Z7587,Z961⟩,⟨Z1783,(R Z5312 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2623 113),Z5859,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3298 127),(R Z6956 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z1132,Z4656,(R Z7726 u108 108),Z1132⟩,⟨Z2107,Z5400,Z2107,Z2107⟩,⟨(R u127 Z2847 127),Z6248,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,Z7117,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,Z7157,(R u65 Z32 65)⟩,⟨Z1191,Z4716,Z7765,Z1191⟩,⟨Z2140,(R (R Z5455 u38 38) u102 102),Z2140,Z2140⟩,⟨Z2896,Z6320,Z2896,Z2896⟩⟩,⟨⟨Z459,Z3878,Z7411,Z459⟩,⟨Z1412,Z5173,Z1412,Z1412⟩,⟨Z2326,Z5702,Z2326,Z2326⟩,⟨Z3092,Z6472,Z3092,Z3092⟩⟩,⟨⟨(R Z723 u80 80),Z4254,(R Z7527 u88 88),(R Z723 u80 80)⟩,⟨(R Z1551 u90 90),(R Z5266 u84 84),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2514 49),(R (R Z5789 u38 38) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3227,Z6650,Z3227,Z3227⟩⟩,⟨⟨(R Z1046 u17 17),Z4522,(R Z7638 u108 108),(R Z1046 u17 17)⟩,⟨Z1871,Z5350,Z1871,Z1871⟩,⟨(R Z2695 u84 84),Z6064,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3417,Z6992,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3716,(R Z7309 u88 88),(R u65 Z225 65)⟩,⟨(R Z1282 u90 90),Z5073,(R Z7809 u108 108),(R Z1282 u90 90)⟩,⟨Z2156,(R (R Z5478 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u113 Z2946 113),(R Z6362 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4138,Z7442,(R u79 Z551 79)⟩,⟨Z1479,(R (R (R Z5199 u38 38) u84 84) u102 102),Z1479,Z1479⟩,⟨Z2352,(R (R Z5722 u38 38) u102 102),Z2352,Z2352⟩,⟨(R Z3121 u108 108),Z6520,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z752 79),Z4294,(R Z7549 u88 88),(R u79 Z752 79)⟩,⟨Z1631,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1631,Z1631⟩,⟨(R u113 Z2537 113),(R (R Z5805 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),Z6692,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z1076,(R Z4576 u100 100),(R Z7673 u108 108),Z1076⟩,⟨Z2001,Z5370,Z2001,Z2001⟩,⟨(R u113 Z2745 113),Z6118,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3501,(R Z7068 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z3765,Z7334,(R u72 Z275 72)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5128 u100 100),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R Z2188 u108 108),Z5607,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2992,(R Z6398 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z648 79),Z4186,(R Z7489 u88 88),(R u79 Z648 79)⟩,⟨Z1503,(R Z5218 u84 84),Z1503,Z1503⟩,⟨Z2390,Z5751,Z2390,Z2390⟩,⟨(R u127 Z3164 127),Z6560,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u26 (R u18 Z882 18) 26),Z4364,Z7567,(R u26 (R u18 Z882 18) 26)⟩,⟨(R Z1734 u38 38),(R Z5300 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2570 113),Z5833,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),Z6937,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z1096,(R (R Z4612 u38 38) u102 102),(R Z7700 u108 108),Z1096⟩,⟨(R (R Z2052 u8 8) u38 38),(R (R Z5386 u38 38) u102 102),(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R Z2803 u102 102),Z6154,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3574,Z7097,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z3831,(R Z7389 u108 108),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1382,(R Z5152 u100 100),Z1382,Z1382⟩,⟨Z2244,Z5647,Z2244,Z2244⟩,⟨(R u63 Z3037 63),Z6438,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z696,(R Z4222 u84 84),(R Z7508 u88 88),Z696⟩,⟨(R u26 Z1519 26),(R (R Z5248 u84 84) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5772 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3211,Z6596,Z3211,Z3211⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4468,Z7596,(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1812 u100 100),(R Z5317 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),Z5870,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,Z6969,Z3317,Z3317⟩⟩,⟨⟨Z1154,Z4666,Z7734,Z1154⟩,⟨Z2113,Z5405,Z2113,Z2113⟩,⟨Z2855,Z6264,Z2855,Z2855⟩,⟨Z3620,(R Z7123 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3668,Z7162,(R u1 Z42 1)⟩,⟨Z1200,(R Z5057 u84 84),Z7775,Z1200⟩,⟨Z2144,Z5460,Z2144,Z2144⟩,⟨Z2906,Z6336,Z2906,Z2906⟩⟩,⟨⟨(R u76 Z489 76),Z3882,Z7423,(R u76 Z489 76)⟩,⟨(R u76 Z1439 76),Z5181,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2331,(R Z5710 u100 100),Z2331,Z2331⟩,⟨Z3096,Z6482,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z729 15),Z4266,(R Z7532 u88 88),(R u15 Z729 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5270 u84 84) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z5793 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),Z6660,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z1053,Z4542,Z7642,Z1053⟩,⟨(R Z1896 u38 38),(R (R Z5354 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6082 u108 108),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3456,Z7006,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3729,(R Z7316 u88 88),(R u65 Z233 65)⟩,⟨Z1287,(R (R Z5079 u38 38) u102 102),(R Z7826 u108 108),Z1287⟩,⟨Z2170,Z5490,Z2170,Z2170⟩,⟨(R u113 Z2955 113),(R Z6370 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4146,(R Z7456 u108 108),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1483,(R Z5204 u84 84),Z1483,Z1483⟩,⟨Z2360,Z5729,Z2360,Z2360⟩,⟨(R u63 Z3126 63),Z6528,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4306,(R Z7553 u88 88),(R (R u79 Z757 79) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5286 u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2541,(R (R Z5809 u38 38) u102 102),Z2541,Z2541⟩,⟨(R u127 Z3258 127),Z6706,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z1080,(R Z4584 u100 100),(R Z7680 u108 108),Z1080⟩,⟨Z2009,(R Z5374 u100 100),Z2009,Z2009⟩,⟨(R Z2776 u38 38),Z6126,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3524,(R Z7082 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z3794,Z7342,(R (R Z298 u66 66) u102 102)⟩,⟨(R u26 Z1311 26),Z5137,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2198,(R Z5613 u100 100),Z2198,Z2198⟩,⟨Z3003,Z6406,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z659 79),(R Z4194 u84 84),(R Z7494 u88 88),(R u79 Z659 79)⟩,⟨(R u26 Z1507 26),(R Z5235 u84 84),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2397,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2397,Z2397⟩,⟨Z3177,Z6568,Z3177,Z3177⟩⟩,⟨⟨Z923,(R Z4432 u100 100),(R Z7573 u108 108),Z923⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5304 u84 84),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2593 u82 82),Z5844,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3274 63),Z6944,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z1122,(R (R Z4620 u38 38) u102 102),Z7710,Z1122⟩,⟨(R u72 Z2066 72),Z5390,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u63 Z2814 63),Z6162,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R Z7102 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z3854,Z7395,(R u1 Z415 1)⟩,⟨Z1392,(R Z5156 u100 100),Z1392,Z1392⟩,⟨Z2250,Z5656,Z2250,Z2250⟩,⟨(R u127 Z3051 127),Z6446,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z704,(R Z4230 u84 84),(R Z7512 u88 88),Z704⟩,⟨Z1530,(R Z5253 u84 84),Z1530,Z1530⟩,⟨Z2467,(R Z5776 u100 100),Z2467,Z2467⟩,⟨Z3215,Z6608,Z3215,Z3215⟩⟩,⟨⟨(R u18 Z974 18),(R (R Z4480 u38 38) u102 102),(R Z7613 u108 108),(R u18 Z974 18)⟩,⟨(R Z1817 u67 67),Z5321,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2647,Z6030,Z2647,Z2647⟩,⟨Z3324,(R Z6977 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z1171,Z4678,(R Z7743 u108 108),Z1171⟩,⟨Z2122,Z5409,Z2122,Z2122⟩,⟨Z2872,Z6284,Z2872,Z2872⟩,⟨Z3637,Z7128,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39213 ok39213)
