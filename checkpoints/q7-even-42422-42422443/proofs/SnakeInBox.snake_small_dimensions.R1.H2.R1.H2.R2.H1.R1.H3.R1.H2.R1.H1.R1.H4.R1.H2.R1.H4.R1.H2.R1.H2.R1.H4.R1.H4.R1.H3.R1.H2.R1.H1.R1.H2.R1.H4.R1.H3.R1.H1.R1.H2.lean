import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s32458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 134148203872304) (lf 57349)) (node (lf 1319055) (lf 7896071233846752313360) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 8265105228598277226574) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 666607514862911496) (lf 7047274567) (lf 7047274567))) (node (node (lf 84122371432581) (lf 3547567) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046897703) (lf 116558433779736) (lf 7046897703) (lf 7046897703)) (node (lf 1513262256791076880) (lf 882810539720867852) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129722499121) (lf 8117414146134136815628) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88520417976457) (lf 3260781) (lf 88520417976457) (lf 88520417976457)) (node (lf 16308953267) (lf 9150548916650155622428) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 6980100132) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 5369102372) (lf 16712130743) (lf 16712130743))) (node (node (lf 3825410069) (lf 963872585778118714) (lf 3825410069) (lf 3825410069)) (node (lf 32439015923739) (lf 138550948364346) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520916) (lf 882810542673657912) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056891) (lf 9002920926362240368678) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1335431) (lf 3359007) (lf 882806689014251576) (lf 1335431)) (node (lf 6509830173) (lf 8265096187314162008080) (lf 6509830173) (lf 6509830173)) (node (lf 14430101703) (lf 8855419056655101018196) (lf 14430101703) (lf 14430101703)) (node (lf 7315742763) (lf 765686708812726280) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3293515) (lf 11476885643) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 9298113859841822457880) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361361107) (lf 860288693830090772) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896979) (lf 828743699055116308) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013723795) (lf 3342709) (lf 12013723795) (lf 12013723795)) (node (lf 16443220117) (lf 8855301942174068244526) (lf 16443220117) (lf 16443220117)) (node (lf 8120885273) (lf 1004418176765280294) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315284664) (lf 103359462211620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 14362001443) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472891) (lf 136352327729216) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321745) (lf 107764958167108) (lf 6510321745) (lf 6510321745)) (node (lf 2056415) (lf 828760191729549360) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 990895278289190972) (lf 4630814725)) (node (lf 15101075617) (lf 7600761203478323494936) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 9298167939321234718810) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868458) (lf 846751503716155400) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537246853) (lf 3342675) (lf 10537246853) (lf 10537246853)) (node (lf 15839084684) (lf 95667980976156) (lf 15839084684) (lf 15839084684)) (node (lf 51132995625029) (lf 1062930883168428052) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329415253) (lf 81370840432660) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268876947) (lf 734172510832263184) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 9150548926545760272430) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 105015708942384) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 129749620490276) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069845) (lf 1117010366271782998) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564735) (lf 9298276011418640646208) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1062958370959122502) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 1062950674377408560) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 1098987168515031110) (lf 11208302727)) (node (lf 127005875364007) (lf 8264961083723387158552) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806795) (lf 1004413776705437704) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194343) (lf 828739301008506892) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 3473761) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 113260167282716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785989) (lf 107764957872164) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 909818389160312868) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 837759151358033948) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 9150539923744552026166) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 14966128688) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 882796790993518630) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730837) (lf 8855139796094808195088) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557171361) (lf 131955757547606) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 115455701016658) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 1062957271447273520) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548869) (lf 3277077) (lf 120953259130928) (lf 548869)) (node (lf 1269903) (lf 9298023783451228373008) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 8265123242996786741326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 828737101985251336) (lf 16040911015) (lf 16040911015))) (node (node (lf 684626317392527492) (lf 3260741) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046832165) (lf 131951596797976) (lf 7046832165) (lf 7046832165)) (node (lf 1728595) (lf 1004418175020449804) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 747678904554389524) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 87970662170764) (lf 3375473) (lf 87970662170764) (lf 87970662170764)) (node (lf 133602945163411) (lf 9298167905236374257692) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 129757338239012) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 129749620228132) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 1135009371618508858) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010609527555859234970) (lf 8265105217603160948794) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135028616763703452) (lf 122607895380024) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007727) (lf 1062940778773151782) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3490079) (lf 909828286778523704) (lf 1335443)) (node (lf 4362346513) (lf 8855401004873196158992) (lf 4362346513) (lf 4362346513)) (node (lf 14430036103) (lf 9150593983432754987092) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 882780298319101960) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3490127) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 9298122867041077215256) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 891794096455729172) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 81369229557780) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 3539321) (lf 14161436819) (lf 14161436819)) (node (lf 134153036513428) (lf 116559910174766) (lf 134153036513428) (lf 134153036513428)) (node (lf 8120967193) (lf 122606687420454) (lf 8120967193) (lf 8120967193)) (node (lf 2056315) (lf 945863679390810148) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 15033720928) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 8265096213702441074752) (lf 12685107357) (lf 12685107357)) (node (lf 123709958095008) (lf 1062972120760156228) (lf 123709958095008) (lf 123709958095008)) (node (lf 2023615) (lf 97861903990832) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 990895279094595644) (lf 10000375941)) (node (lf 352291) (lf 8855139800492854706200) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 9298276029010826690656) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484331) (lf 990866690986868744) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301739535) (lf 3277145) (lf 5301739535) (lf 5301739535)) (node (lf 1433647) (lf 7822239228152575868956) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 122606686879780) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681444) (lf 9002956945263654748180) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14295408787) (lf 10939924496) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 7084387493895012302902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 107764957872176) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084797) (lf 1098993765584617508) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569877) (lf 1117024657037197347) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 123159127523406) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1004418179181199434) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 103359462211632) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 120953259130960) (lf 11208417415)) (node (lf 1035927981531652258) (lf 102264782405656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405532717199) (lf 1004423672310235144) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 747674510937079820) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143082815497) (lf 3162467) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737416622097) (lf 123155772080156) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 111063492804644) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114389) (lf 1062940778772611108) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 10469531676) (lf 10268893331) (lf 10268893331)) (node (lf 16711622839) (lf 105565599039546) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 134148203995184) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 91266444820518) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939732) (lf 7895990169053459496976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231151800) (lf 131956025983066) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1099000918718709842) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 108858631045168) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 134148204068912) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 123154966773776) (lf 1564823) (lf 1564823)) (node (lf 1026937276495052932) (lf 9298239990318203011150) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720617126) (lf 990866690986508296) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 2885804043) (lf 3211591) (lf 2885804043) (lf 2885804043)) (node (lf 3825606665) (lf 8265069170114444247064) (lf 3825606665) (lf 3825606665)) (node (lf 102158438020456222141603906) (lf 105013292859412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175186156) (lf 882786895388770324) (lf 16175186156) (lf 16175186156))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 12416606357) (lf 7084387489496965791790) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568553951382) (lf 1004396186532397094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131113) (lf 846777889042399268) (lf 8121131113) (lf 8121131113))) (node (node (lf 101715631349897) (lf 963875884313002048) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227823600260169882) (lf 9298239979323086733370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 1004411581171810364) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 909820588183650346) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1062950674377605176) (lf 1409359877)) (node (lf 10805813393) (lf 9150593946049359642640) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 8855419057754612645974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 74773770403848) (lf 16846250187) (lf 16846250187))) (node (node (lf 1206980094371930122) (lf 3244369) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 129204361715851) (lf 8855446045267516456984) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929188018558074372242) (lf 945837291984273428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 1098959680723877908) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 136351119769646) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 882810541734133802) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 108858631045156) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 1008919577168183374) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 8265105220901695832128) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1004413780866187334) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 846777889042399280) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 1062957271447371844) (lf 1543577607)) (node (lf 1466531) (lf 95667712540696) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 630578720997998600) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416036) (lf 1062924286098735112) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956875) (lf 3473755) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 8264979100320919928860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241820693) (lf 12818186276) (lf 6241820693) (lf 6241820693)) (node (lf 13724936103172250566740) (lf 1098959680724336660) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876933) (lf 837759151089598488) (lf 10268876933) (lf 10268876933)) (node (lf 4362543159) (lf 105565330604086) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029609626) (lf 122609103093808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 134148204068900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 83572547584016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 117661971955796) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 1062972121162809418) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 1062952873400696880) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3326269) (lf 1062964968028962898) (lf 1122313)) (node (lf 3288653861) (lf 7822284261949826400280) (lf 3288653861) (lf 3288653861)) (node (lf 1071978770998050958) (lf 1098953083654496264) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 891789696731316236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44533509398537) (lf 3342691) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583834161) (lf 9150512887853136592924) (lf 7583834161) (lf 7583834161)) (node (lf 134705007206549) (lf 115461539381284) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513108) (lf 93463857414180) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159251) (lf 837769597188259894) (lf 12282159251) (lf 12282159251)) (node (lf 12953526425) (lf 8855301948771138011194) (lf 12953526425) (lf 12953526425)) (node (lf 123709890977949) (lf 1004410480989077554) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664395965) (lf 7453286337776762372134) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270351) (lf 7084387473004291375120) (lf 270351) (lf 270351)) (node (lf 565315) (lf 136354475212896) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1062972122370768988) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 945866977925742640) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 846777890384609336) (lf 1335429)) (node (lf 8191210140627507527822) (lf 7896134284241535614992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 8855401042256591503444) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8121098345) (lf 747672308155727880) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476770955) (lf 3162443) (lf 11476770955) (lf 11476770955)) (node (lf 10920724719606016802824) (lf 8043735262827291246616) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 102158438020456222074355730) (lf 105013292957716) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 1062930883167944724) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 16443138197) (lf 105564793733166) (lf 16443138197) (lf 16443138197)) (node (lf 8120885333) (lf 1004410480183771174) (lf 8120885333) (lf 8120885333)) (node (lf 136905775554745) (lf 990893079265738788) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 828746454143238280) (lf 1116998271643877440) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860061) (lf 117660629778496) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 945863680263340100) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 828755796904312874) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483134469) (lf 3375401) (lf 1062950674377801784) (lf 2483134469)) (node (lf 12953329817) (lf 9298275985030361579536) (lf 12953329817) (lf 12953329817)) (node (lf 13289160840) (lf 9298167937122211463254) (lf 13289160840) (lf 13289160840)) (node (lf 1941613) (lf 828737103596027912) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 3195219) (lf 9731940491) (lf 9731940491)) (node (lf 15906201741) (lf 9298239960631389061144) (lf 15906201741) (lf 15906201741)) (node (lf 6241820755) (lf 105013293416468) (lf 6241820755) (lf 6241820755)) (node (lf 9224480056519836713138) (lf 8117450179329202356244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981044251920580612) (lf 3383707) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 9150539919346505515054) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 1004423674591936554) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 111057654333476) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 1008922875703066708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548445) (lf 9150593972437638709312) (lf 1548445) (lf 1548445)) (node (lf 942183) (lf 990900776048754758) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 101160438923312) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764852231) (lf 3309875) (lf 1062957271447568452) (lf 4764852231)) (node (lf 3691307015) (lf 7084369463003828371480) (lf 3691307015) (lf 3691307015)) (node (lf 1053962173196812426) (lf 74771018940424) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960495) (lf 666609716033650700) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 3293533) (lf 11745222795) (lf 11745222795)) (node (lf 855780147877691534) (lf 7822284264148849655836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045637) (lf 122607492284452) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576213) (lf 828753594659684388) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670533) (lf 963877532842246168) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639543) (lf 123157516910646) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 122609640030256) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 7453250308979743342630) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 9297843639466133225488) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241712) (lf 136353669906516) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990851) (lf 14966128720) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 107757508788272) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9739988966106397196292) (lf 3440961) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3825606695) (lf 8855301930079440338968) (lf 3825606695) (lf 3825606695)) (node (lf 53331750412305) (lf 105012755988492) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 1062926485121531916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 82209907429036952849072140) (lf 3309929) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11289920813158002606098) (lf 9150539909450900865052) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653364884) (lf 120952655151140) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986667575) (lf 103358119936036) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780440) (lf 117660227125306) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 139103322218709) (lf 1004423675128807474) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345000124) (lf 7748542329347709157414) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 188431) (lf 8855274904083629555728) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 138555109113976) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 134148204068959) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 115454224498736) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 115455700910128) (lf 90117)) (node (lf 1564833) (lf 8265006115321614434320) (lf 1564833) (lf 1564833)) (node (lf 1459221260487139394) (lf 8855401038958056620110) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274535) (lf 666607517010395144) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907717) (lf 3178821) (lf 9731907717) (lf 9731907717)) (node (lf 7046750217) (lf 117657945423896) (lf 7046750217) (lf 7046750217)) (node (lf 1513271052884099088) (lf 891789698409218060) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926084153425) (lf 990868890010124300) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 720655664502898824) (lf 3309933) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550824083) (lf 8265123215508996046876) (lf 12550824083) (lf 12550824083)) (node (lf 5839151175) (lf 14966128676) (lf 5839151175) (lf 5839151175)) (node (lf 16577880279) (lf 115454224236580) (lf 16577880279) (lf 16577880279))) (node (node (lf 84626873552489231146975240) (lf 1008908582051905594) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 9150512904345811009594) (lf 67623924949035) (lf 67623924949035)) (node (lf 1008927827197329564) (lf 1004410481391730744) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056879) (lf 91266445082662) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597575) (lf 3408159) (lf 9002893914660080746552) (lf 1597575)) (node (lf 2214797329) (lf 8855391997673941401616) (lf 2214797329) (lf 2214797329)) (node (lf 15503843527) (lf 9150566961834990714964) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 801715503818473480) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3342667) (lf 13624369291) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 8265105198911463276568) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410819158163) (lf 1004406080929234964) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332403) (lf 846758097833033748) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 103366442500244) (lf 9150449847353957941294) (lf 103366442500244) (lf 103366442500244)) (node (lf 8120967253) (lf 1004423674323501094) (lf 8120967253) (lf 8120967253)) (node (lf 136905708437688) (lf 990895278289027108) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6107144219) (lf 14362632278) (lf 6107144219) (lf 6107144219)) (node (lf 1548475) (lf 138551351017536) (lf 1548475) (lf 1548475)) (node (lf 8657838161) (lf 107759119622212) (lf 8657838161) (lf 8657838161)) (node (lf 2056383) (lf 846774590507466800) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3260715) (lf 103361072988220) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 7822122132363240767512) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 58829979639883) (lf 9298276025712291807322) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441399517284) (lf 8707709954294892953608) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 702640716170477700) (lf 3178841) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129754989936780) (lf 7822203199355556839452) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327672045651) (lf 1098983322371915796) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867109) (lf 1098959680724140052) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 117108257235091) (lf 819744752043212816) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418983) (lf 8855446057362144362542) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 105015977410608) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 134148203872292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129505521685) (lf 1117012567442522202) (lf 51129505521685) (lf 51129505521685)) (node (lf 532543) (lf 116562057658446) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1098987168514957382) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 1098979471933243440) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 990902974870585418) (lf 13355786375)) (node (lf 127005338427527) (lf 9150404799263056248856) (lf 127005338427527) (lf 127005338427527)) (node (lf 100949364644900102929465358) (lf 945830694914506760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 76972793561100) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 3490145) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362477615) (lf 116558702215196) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206611) (lf 107758515421220) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980582645) (lf 91264834125860) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691192343) (lf 864780749122306076) (lf 3691192343) (lf 3691192343)) (node (lf 8120639513) (lf 9298113876334496874550) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 129749620613168) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245789) (lf 909818389160394790) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730829) (lf 9150287701274697891856) (lf 121508719730829) (lf 121508719730829)) (node (lf 141300197728441) (lf 136353804124246) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 122609640210514) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 1098986069003108400) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 90119) (lf 3293461) (lf 1062970465587003440) (lf 90119)) (node (lf 1564827) (lf 113259361976336) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 9150566958536455831630) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 846751500763168776) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3293509) (lf 1138699) (lf 1138699)) (node (lf 3825508361) (lf 136349643374616) (lf 3825508361) (lf 3825508361)) (node (lf 63228026200147) (lf 76972794044428) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991730552880) (lf 81367081975828) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 87970662170760) (lf 3408241) (lf 87970662170760) (lf 87970662170760)) (node (lf 133603213598867) (lf 9150666010240467468316) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 134153237332004) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 134148203610148) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954912905) (lf 12885426211) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150620029098) (lf 9150566947541339553850) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232471708) (lf 1098983324787834936) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1007711) (lf 1098969576328986662) (lf 1007711) (lf 1007711)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 945857082321141816) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 9150548910053085855760) (lf 6509830161) (lf 6509830161)) (node (lf 15503777927) (lf 9150666041026793046100) (lf 15503777927) (lf 15503777927)) (node (lf 15906726059) (lf 909801896485978120) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3539279) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772016811) (lf 8265123213309972791320) (lf 15772016811) (lf 15772016811)) (node (lf 133605092909203) (lf 1004411578487455764) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 990873288056373268) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134153036562580) (lf 117659421818926) (lf 134153036562580) (lf 134153036562580)) (node (lf 1549304248956272724) (lf 1062972118746890278) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389615707) (lf 990899676335603748) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 16107462768) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 8855392024062220468288) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564941984) (lf 1098986074036666436) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 990889780730806320) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221601413) (lf 3440943) (lf 9003002003250161090620) (lf 13221601413)) (node (lf 417827) (lf 9150287705672744402968) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 9298276037806919712880) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 74773770665992) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301723147) (lf 3359067) (lf 5301723147) (lf 5301723147)) (node (lf 26941189349415) (lf 9150404801462079504412) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 105014769303588) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681428) (lf 990873288862040084) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 86321931657349) (lf 927831143100301328) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 102266795671606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 107758515421232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019293) (lf 120953259130916) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569869) (lf 1117024659922944112) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 131955220676686) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 1004423676739420234) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 945859281344233520) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 1098999263142838352) (lf 13355901063)) (node (lf 1035923583015338118) (lf 8043618169236979400728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532684431) (lf 74773770788872) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 828739301008605196) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175837705) (lf 3195235) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446959) (lf 131951865233436) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470319253) (lf 122609103093796) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549861) (lf 1098969576328445988) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893319) (lf 981874339434151964) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 7822284280641524072506) (lf 106115288719513) (lf 106115288719513)) (node (lf 12839492374438441861204) (lf 134155384815664) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224653533) (lf 1062940778772693030) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939724) (lf 8264925050528321617936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545760) (lf 136354072559706) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852630117) (lf 120953259155548) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 1062958370958917680) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1099008059235991600) (lf 1106053)) (node (lf 1826967) (lf 131951059927056) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 9298276019115222040654) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 74773770305544) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033517067) (lf 3227975) (lf 5033517067) (lf 5033517067)) (node (lf 7046897713) (lf 9150512885654113337368) (lf 7046897713) (lf 7046897713)) (node (lf 102157552558725185994768402) (lf 122605478903828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663541484) (lf 945837291111481364) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3422724115) (lf 3506545) (lf 3422724115) (lf 3422724115)) (node (lf 16443187379) (lf 102266258800686) (lf 16443187379) (lf 16443187379)) (node (lf 1108007568553853078) (lf 105014500917286) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 882806686598234148) (lf 8121131065) (lf 8121131065))) (node (node (lf 6789122479188201341064) (lf 963877535526600768) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 9298276008120105762874) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 122608163815484) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 93465468076074) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 1098979471933440056) (lf 2483101701)) (node (lf 12953329821) (lf 9298167898639304491024) (lf 12953329821) (lf 12953329821)) (node (lf 13356277897) (lf 9150566962934502342742) (lf 13356277897) (lf 13356277897)) (node (lf 16846250155) (lf 1062924286098276360) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206980094170578948) (lf 3293521) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8633913991695749628042) (lf 9150593950447406153752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 1004418175557320724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 846758099175309332) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 138550143057966) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 1004410480452206634) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 1062958370958917668) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 1080977171206242382) (lf 12550627467) (lf 12550627467)) (node (lf 12953559197) (lf 8855401031261475225664) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 122608834707526) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 882806686598234160) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 9002956971651933814852) (lf 2617319431)) (node (lf 1315106069256880132) (lf 7895990173451506008088) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1053962173398212802) (lf 105012487553032) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 1098953083654569992) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 3490139) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 8855274910680699322396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852433477) (lf 6375735332) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028083) (lf 765703198936973348) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108257235077) (lf 864780748853870616) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558553) (lf 7822284278442500816950) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 12818448432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1099008059235991588) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736230924) (lf 7895891089861657165840) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 119860995244116) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1099000918181838922) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 1098981670956531760) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13745036271621) (lf 3350935) (lf 1098993765584797778) (lf 13745036271621)) (node (lf 3825524773) (lf 7896071238244798824472) (lf 3825524773) (lf 3825524773)) (node (lf 1071978770998018190) (lf 1099000913752653832) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 909804095509233676) (lf 1974385) (lf 1974385))) (node (node (lf 82208726765350394861289480) (lf 3211625) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583703057) (lf 7896161312436369653788) (lf 7583703057) (lf 7583703057)) (node (lf 134704470204565) (lf 115455096930340) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 93465468026916) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 864791194952532022) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 9150449853951027707962) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766869) (lf 891810589130145842) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104127525053) (lf 828753597881057318) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778273) (lf 102264245534736) (lf 778273) (lf 778273)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1099000919389798492) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 111057654333488) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 8117414170323392626744) (lf 1597573)) (node (lf 2214830105) (lf 8855364976076177129488) (lf 2214830105) (lf 2214830105)) (node (lf 12027664488512300269574) (lf 9150548947436481200212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 6789149491433807593480) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624254603) (lf 3195211) (lf 13624254603) (lf 13624254603)) (node (lf 10920940896786848202760) (lf 8265096191712208519192) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 120410953392339) (lf 122605479002132) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986913395) (lf 1098959680723779604) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403094675) (lf 3228021) (lf 10403094675) (lf 10403094675)) (node (lf 12685090965) (lf 7822284274044454305838) (lf 12685090965) (lf 12685090965)) (node (lf 5839167513) (lf 1004411579695415334) (lf 5839167513) (lf 5839167513)) (node (lf 141303956283577) (lf 101162049536036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 828750302635278472) (lf 14227767331) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311901) (lf 119859653066816) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 891806191687614506) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 8117450201319434911804) (lf 4630618117)) (node (lf 15100813465) (lf 6862891440528599253016) (lf 15100813465) (lf 15100813465)) (node (lf 13289160840) (lf 9150666042126304673878) (lf 13289160840) (lf 13289160840)) (node (lf 68727060930661) (lf 828737105206640648) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537246859) (lf 3227987) (lf 10537246859) (lf 10537246859)) (node (lf 15906349197) (lf 9298275989428408090648) (lf 15906349197) (lf 15906349197)) (node (lf 5704933445) (lf 81370840555540) (lf 5704933445) (lf 5704933445)) (node (lf 2007157) (lf 9002893894868871446548) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957911) (lf 9298113871936450363438) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 93465468461098) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 1098989367538040868) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 1080980469741125716) (lf 1286173) (lf 1286173)) (node (lf 2072765) (lf 9298167925027583557696) (lf 2072765) (lf 2072765)) (node (lf 942187) (lf 1004423676470984774) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 945857082320945200) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3326259) (lf 1098986069003403332) (lf 4765048839)) (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 105012487651336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 666609717644263436) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706443) (lf 3318163) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664260774) (lf 8265006121918684200988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 105015708942372) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549875) (lf 846767993437601828) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295474325) (lf 1008895936929988632) (lf 14295474325) (lf 14295474325)) (node (lf 66524279136281) (lf 131953610063926) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555816989) (lf 122610311200816) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 801731996492890150) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682637) (lf 6862891436130552741904) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 138552693194836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 134155384815696) (lf 1990819) (lf 1990819)) (node (lf 9482761497348356702400) (lf 945863679390810160) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 84122371432583) (lf 3473729) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288653833) (lf 9150449835259330035736) (lf 3288653833) (lf 3288653833)) (node (lf 62127843434513) (lf 76972189581324) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186217) (lf 828739302619283468) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 82209907429036952849072136) (lf 3178861) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11289920815357025861650) (lf 9298113862040845713436) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098995421161226388) (lf 122610311200804) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130803) (lf 107756703318052) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 1080963977066709046) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 122607492726834) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513899808129212) (lf 8117477210822571278374) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614215221262) (lf 9150422809263519252496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 7896161339924160348238) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 134155384815720) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 120952453726256) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 1062964968028782640) (lf 155653)) (node (lf 1826977) (lf 8855301925681393827856) (lf 1826977) (lf 1826977)) (node (lf 1459212463387459588) (lf 9150548944137946316878) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 6912794663) (lf 747672307484622856) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778629) (lf 3195205) (lf 10268778629) (lf 10268778629)) (node (lf 3825606693) (lf 119856968712216) (lf 3825606693) (lf 3825606693)) (node (lf 12396716473473078771728) (lf 1004411577950584844) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129454063665) (lf 945832894541742092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 720655664502898824) (lf 3342701) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16308986035) (lf 9150566931048665137180) (lf 16308986035) (lf 16308986035)) (node (lf 7986667603) (lf 129755190755364) (lf 7986667603) (lf 7986667603)) (node (lf 16577880247) (lf 120952453464100) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122774184073) (lf 1080966176089964602) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 9150539925943575281722) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 1004411580903374904) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056863) (lf 990883184466690086) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3440927) (lf 891813888269008952) (lf 1204363)) (node (lf 4362346521) (lf 9150539902853831098384) (lf 4362346521) (lf 4362346521)) (node (lf 13893165191) (lf 9298140914424935563348) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 828737101985349640) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3359055) (lf 13624500363) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 8855401009271242670104) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133604958691475) (lf 882810540257738772) (lf 133604958691475) (lf 133604958691475)) (node (lf 7718199347) (lf 882786895388868628) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 134153036562610) (lf 9298023799943902789678) (lf 134153036562610) (lf 134153036562610)) (node (lf 6510256153) (lf 105014501376038) (lf 6510256153) (lf 6510256153)) (node (lf 140754200477880) (lf 103361072824356) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6107389979) (lf 14631067738) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 7896134310629814681664) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095471648) (lf 122608700686404) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 882803388063301680) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 1062952873400860732) (lf 10000343173)) (node (lf 303139) (lf 8043483061248158040088) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 9150666047623862812768) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441600868452) (lf 882780300735184904) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 129754989936780) (lf 7084369465202851627036) (lf 129754989936780) (lf 129754989936780)) (node (lf 51132995624981) (lf 1099000914557960212) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 8117513229723985657876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312403) (lf 837759150552727568) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 9150593962542034059310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 103360468844592) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 990907372917112868) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1080987066810892384) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 117661569302606) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1099000917913403462) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 882808885621522480) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 945866979402203210) (lf 11208351879)) (node (lf 127005875298439) (lf 9297978751853001097240) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929432590) (lf 1004418174752014344) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 1098955282677268492) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 3288719377) (lf 117658213859356) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785941) (lf 122608700391460) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641205973) (lf 990883183660941348) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838675991) (lf 10469269532) (lf 5838675991) (lf 5838675991)) (node (lf 12953526455) (lf 9150566945342316298294) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 129757338239024) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 91264834207782) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6936696433977169445004) (lf 95667175669776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197728417) (lf 138552827412566) (lf 141300197728417) (lf 141300197728417)) (node (lf 7852597349) (lf 1062972121699680338) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 909835981346619440) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3326229) (lf 1098999263142838320) (lf 155655)) (node (lf 1826971) (lf 116557896908816) (lf 1826971) (lf 1826971)) (node (lf 15369674949) (lf 9150593980134220103758) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 882780298319003656) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3342661) (lf 2885787659) (lf 2885787659)) (node (lf 7046897701) (lf 138548666662936) (lf 7046897701) (lf 7046897701)) (node (lf 63228026216531) (lf 122604942589964) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541484) (lf 828743699055018004) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662154376) (lf 3441009) (lf 87970662154376) (lf 87970662154376)) (node (lf 8929061901273685835922) (lf 9298239962830412316700) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 134148203995172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 97863514603556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715631349909) (lf 12886237248) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227824150620029082) (lf 9298167921729048674362) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 1099000916973879352) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 846770192460939306) (lf 974959) (lf 974959)))) (node (node (node (lf 1089541) (lf 3178789) (lf 990893079265935416) (lf 1089541)) (node (lf 6510092321) (lf 9298122862643030704144) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 9298276022413756923988) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 74772159791112) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559941) (lf 3178833) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550758539) (lf 9150566928849641881624) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056162730178) (lf 1004413777510744084) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 81370840170516) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 123156980039726) (lf 1499191) (lf 1499191)) (node (lf 1549291054145634328) (lf 1099000915765919782) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389615675) (lf 107759119400996) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 16912769148) (lf 14698127515) (lf 14698127515)) (node (lf 1581245) (lf 9150539929242110165056) (lf 1581245) (lf 1581245)) (node (lf 1153045214564941984) (lf 1098986069003329604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 97863514603568) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 1062952873401057340) (lf 13221666949)) (node (lf 1368227) (lf 9297861658262689251352) (lf 1368227) (lf 1368227)) (node (lf 12175328519691862294538) (lf 12818571300) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 1098953083654373384) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301723143) (lf 3391835) (lf 5301723143) (lf 5301723143)) (node (lf 25841409253391) (lf 102265050841116) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241820741) (lf 122606955348004) (lf 6241820741) (lf 6241820741)) (node (lf 13724918087124272316500) (lf 9003001981259928535060) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537345173) (lf 1008895936393117712) (lf 10537345173) (lf 10537345173)) (node (lf 9076653868811560468630) (lf 7822257256844736544822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 122608700391472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1098999263142838308) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 5756068777307456864272) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 136353267253326) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 111057654505546) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 990895278289027120) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 134148204068944) (lf 13356032135)) (node (lf 1035927981061849222) (lf 9297996766251510611992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998051014) (lf 122604674154504) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 846753699786522636) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 3260771) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695688721) (lf 136349911810076) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206597) (lf 12818448420) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 93461709930532) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282175639) (lf 1008895937198424092) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 7896071256936496496698) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890978005) (lf 860288695843356722) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664527069) (lf 1098969576328527910) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414155484147122316) (lf 8855220860888101011472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151776) (lf 138553095848026) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315693637) (lf 122610311299164) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 1098987168514752560) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 97863514849330) (lf 1138821)) (node (lf 1564815) (lf 136349106503696) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 8043744303011894837332) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 1062924286098178056) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3260743) (lf 9597722763) (lf 9597722763)) (node (lf 7046832137) (lf 9298086838244058185752) (lf 7046832137) (lf 7046832137)) (node (lf 102158438002440724053245970) (lf 1004393986301149204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17181843694) (lf 990873288056274964) (lf 17181843694) (lf 17181843694))) (node (node (lf 5570207763) (lf 3539313) (lf 5570207763) (lf 5570207763)) (node (lf 12685041813) (lf 7822257252446690033710) (lf 12685041813) (lf 12685041813)) (node (lf 9076798001593970114710) (lf 122606686961702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 101160438923300) (lf 8121032761) (lf 8121032761))) (node (node (lf 720660063086346376) (lf 1008911880586788928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026781) (lf 113262583201856) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 1004411581708681284) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 1098971775351783466) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 9002956965054864048184) (lf 4630585349)) (node (lf 15100813469) (lf 9150666003643397701648) (lf 15100813469) (lf 15100813469)) (node (lf 1622212) (lf 8855446079352376918102) (lf 1622212) (lf 1622212)) (node (lf 15772246187) (lf 1098953083654111240) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206980094371930116) (lf 3342673) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12684976269) (lf 9298167903037351002136) (lf 12684976269) (lf 12684976269)) (node (lf 8929206034056095482002) (lf 990873288258060308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 846758100785922068) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 3539325) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 8265096203806836424750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 1004413778987139114) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 1098987168514752548) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 963886879429279828) (lf 14698111115) (lf 14698111115)) (node (lf 16980123837) (lf 9150548936441364922432) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 945864779774967878) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 891813885987192880) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764803079) (lf 3227955) (lf 990899677141106756) (lf 4764803079)) (node (lf 1368103) (lf 8264925054926368129048) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 122604673597448) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 666609713886167052) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 3539291) (lf 11745239183) (lf 11745239183)) (node (lf 96218744414351) (lf 9150422815860589019164) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704818709) (lf 14965669924) (lf 5704818709) (lf 5704818709)) (node (lf 136905641320661) (lf 91262686642212) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14295441557) (lf 10939990040) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023607) (lf 9150449851752004452406) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 6375997488) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 765703199339659302) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 8264825971336519286800) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222010417) (lf 123159530176596) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 122609640030288) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 891820483057057840) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1140924421) (lf 3375425) (lf 1098999263142936668) (lf 1140924421)) (node (lf 2617548809) (lf 8043645190834743672856) (lf 2617548809) (lf 2617548809)) (node (lf 8781650092016033906830) (lf 860268902083624972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 990868890009862156) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907356971112272592904) (lf 3228009) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 62126769446929) (lf 8043735265026314502172) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098999269653364932) (lf 122609640030244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147479) (lf 97859890708516) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159239) (lf 12215148598) (lf 12282159239) (lf 12282159239)) (node (lf 16711622809) (lf 113262180548666) (lf 16711622809) (lf 16711622809)) (node (lf 121510733455517) (lf 1004411580500721714) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131228) (lf 846767996390572070) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 7896044212248988041232) (lf 221199) (lf 221199)) (node (lf 614467) (lf 136355548954736) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 129749620686943) (lf 6778560549) (lf 6778560549)) (node (lf 3260685) (lf 1062960569982206000) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 846777891995222072) (lf 1138823)) (node (lf 2214830097) (lf 9298086833846011674640) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 9298122900026426048596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 747672311913824264) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3244363) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 8855392002071987912728) (lf 1400875) (lf 1400875)) (node (lf 133605092925651) (lf 860285395295158292) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 747678905225494548) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 16443220153) (lf 7896071250339426730030) (lf 16443220153) (lf 16443220153)) (node (lf 8120967255) (lf 1004413778718703654) (lf 8120967255) (lf 8120967255)) (node (lf 140754200477940) (lf 1062950674377408548) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 828750302635262088) (lf 14228414548) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1423172670715281436) (lf 123158187999296) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1827023) (lf 990899676537126980) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 990885382684540970) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3506473) (lf 882808888037507132) (lf 2483200005)) (node (lf 12953329809) (lf 7084252369413516525592) (lf 12953329809) (lf 12953329809)) (node (lf 1622152) (lf 9298276023513268551766) (lf 1622152) (lf 1622152)) (node (lf 13429788193594314408036) (lf 846751502105542664) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940485) (lf 3277139) (lf 9731940485) (lf 9731940485)) (node (lf 12617859212) (lf 6862972507520915324956) (lf 12617859212) (lf 12617859212)) (node (lf 7852433491) (lf 122605479460884) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867123) (lf 891794097059708948) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981046451145187332) (lf 3539327) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135802102669491) (lf 8265105211006091182126) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 122606955855914) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 120952453726244) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 1117009266760155220) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 9150666030031676768320) (lf 16980091037) (lf 16980091037)) (node (lf 876611) (lf 108858631249990) (lf 876611) (lf 876611)) (node (lf 8658034785) (lf 990893079265738800) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 945864780378947654) (lf 9597689991)) (node (lf 56628540137479) (lf 7822239225953552613400) (lf 56628540137479) (lf 56628540137479)) (node (lf 1695823) (lf 1004410478170505224) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 747674506507878412) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 3375457) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 8855301932278463594524) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 122607894986788) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662549) (lf 882796790993436708) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408773) (lf 1116982327987077144) (lf 14295408773) (lf 14295408773)) (node (lf 4362543129) (lf 136351656640566) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605909) (lf 12818645040) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 828753594659766310) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386137229) (lf 7084252365015470014480) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288176160) (lf 119861129461846) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1597603) (lf 990907373118521426) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 990899676335603760) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9731907719) (lf 3506497) (lf 9731907719) (lf 9731907719)) (node (lf 7046832167) (lf 9298023787849274884120) (lf 7046832167) (lf 7046832167)) (node (lf 62128917192721) (lf 122604942032908) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 8117396131735627300876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907429036952849055752) (lf 3195245) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12550856883) (lf 8043744272225569259548) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 6979837988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 108856349163556) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910037) (lf 864793393975787578) (lf 1677910037) (lf 1677910037)) (node (lf 33539064487979) (lf 131953878499386) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 1062972119552196658) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 909818391173873702) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319067) (lf 105562780467216) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 8265096221399022469198) (lf 1663171) (lf 1663171)) (node (lf 134156258156740) (lf 1099008066416705644) (lf 134156258156740) (lf 134156258156740)) (node (lf 3440913) (lf 6979977264) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 1098993765584617520) (lf 286725)) (node (lf 1269911) (lf 9150449830861283524624) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 9298122896727891165262) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 74770012209160) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268844169) (lf 3227973) (lf 10268844169) (lf 10268844169)) (node (lf 3288637449) (lf 123155503644696) (lf 3288637449) (lf 3288637449)) (node (lf 1513271053890756624) (lf 945832893937762316) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111225898279995991999184944) (lf 1098955282677825548) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 79724123619464) (lf 3285391) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 8855446047466539712540) (lf 16308920467) (lf 16308920467)) (node (lf 7986667591) (lf 129749620613156) (lf 7986667591) (lf 7986667591)) (node (lf 16577781975) (lf 6979715108) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 1116994973108994106) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550600218) (lf 9298113878533520130106) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 105015709335608) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 9003001991155533185062) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3473695) (lf 909828285167910968) (lf 1335435)) (node (lf 6509830169) (lf 8265105194513416765456) (lf 6509830169) (lf 6509830169)) (node (lf 15503909063) (lf 8855446078252865290324) (lf 15503909063) (lf 15503909063)) (node (lf 16846266603) (lf 846751500763267080) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 9150548914451132366872) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 1004410478975811604) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 909808493555744788) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 134152768077972) (lf 113261375242286) (lf 134152768077972) (lf 134152768077972)) (node (lf 8120868889) (lf 91266445205542) (lf 8120868889) (lf 8120868889)) (node (lf 140754200461496) (lf 1062952873400696868) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10537361555) (lf 15033172003) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 8855365002464456196160) (lf 16980091067) (lf 16980091067)) (node (lf 140752589668572) (lf 1062957277017636932) (lf 140752589668572) (lf 140752589668572)) (node (lf 2023647) (lf 909824986230177840) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 9002956967253887303740) (lf 13221568645)) (node (lf 319523) (lf 8264843990133075312664) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 9298240000213807661152) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177963) (lf 909801896888844296) (lf 16175177963) (lf 16175177963))) (node (node (lf 3154255887) (lf 3227993) (lf 3154255887) (lf 3154255887)) (node (lf 15839232140) (lf 100066027552796) (lf 15839232140) (lf 15839232140)) (node (lf 64327135158341) (lf 105014500835364) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 945837292588253204) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117108525670547) (lf 864780748316999696) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 9150666020136072118318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 122608163455024) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 115455700910116) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237020685) (lf 1117015863829921888) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 119860592590926) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 122609103142986) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 909830483788398640) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 1098989367538286666) (lf 13355835527)) (node (lf 819750800901554310) (lf 7084387477402337886232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813078204559) (lf 990866691188293640) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 747674507178983436) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898509) (lf 3539297) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703087) (lf 119857237147676) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319301) (lf 122608834625572) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114405) (lf 91266444738596) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838921751) (lf 10940022812) (lf 5838921751) (lf 5838921751)) (node (lf 12416639129) (lf 9150593966940080570422) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 134153237332016) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 990883183661023270) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117288054694580748428) (lf 7822203192758487072784) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118368) (lf 123159932829786) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047258181) (lf 1098993770618060882) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 108857020432432) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 129749620686896) (lf 155659)) (node (lf 1237135) (lf 117657408552976) (lf 1237135) (lf 1237135)) (node (lf 14295801989) (lf 9298167932724164952142) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 74772159692808) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3162439) (lf 5033271307) (lf 5033271307)) (node (lf 7046733833) (lf 7896134288639582126104) (lf 7046733833) (lf 7046733833)) (node (lf 50033618214931) (lf 1099000914021089292) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541484) (lf 846758097832935444) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 12685090995) (lf 9298275991627431346204) (lf 12685090995) (lf 12685090995)) (node (lf 999917328870719638) (lf 134155384815652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 1062947375842476068) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 13087801408) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150619963546) (lf 9150666026733141884986) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 1004410481660166204) (lf 794719) (lf 794719)) (node (lf 974943) (lf 882798990016774186) (lf 974943) (lf 974943)))) (node (node (node (lf 872488965) (lf 3195173) (lf 101162049732664) (lf 872488965)) (node (lf 10805813401) (lf 8855446040869469945872) (lf 10805813401) (lf 10805813401)) (node (lf 118211393151111) (lf 8265123247394833252438) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 990866690986606600) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206973497100812292) (lf 3211601) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15772115115) (lf 9298140881439586730008) (lf 15772115115) (lf 15772115115)) (node (lf 8043744303020015894674) (lf 122605479264276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 1062930883168043028) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496389) (lf 3375485) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772796967) (lf 131953073193006) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248956256280) (lf 1004400584847409194) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8255332443) (lf 1062957271447273508) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627475) (lf 981897979403911246) (lf 12550627475) (lf 12550627475)) (node (lf 12953559197) (lf 9298113881832055013440) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668512) (lf 1099000917779185732) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445859000902036996286) (lf 1062947375842476080) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1105927) (lf 3506479) (lf 107759119499332) (lf 1105927)) (node (lf 1400995) (lf 6715398552731947221016) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 14966128703) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484325) (lf 990866691792273416) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 3440987) (lf 5301985295) (lf 5301985295)) (node (lf 61026049810471) (lf 7822257242551085383708) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852499029) (lf 4228251684) (lf 7852499029) (lf 7852499029)) (node (lf 13724936101522781798484) (lf 1062930883168501780) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525703317) (lf 1080953530431176720) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 9150422830154240180278) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 122608834625584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 129749620686884) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 7084234350616960499728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 138552290541646) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 122609103339594) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 103361072824368) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 990907373722501202) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 105563317338136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999912930287337614) (lf 1062924286098661384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 882782497342357516) (lf 16040714415) (lf 16040714415))) (node (node (lf 44533509398541) (lf 3309923) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477585) (lf 138548935098396) (lf 4362477585) (lf 4362477585)) (node (lf 121510330671253) (lf 14965932068) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 909820588183601188) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 11678277678) (lf 14429659287) (lf 14429659287)) (node (lf 136901614297241) (lf 8265006138411358617658) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218715) (lf 882810542271004722) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 6936777503711955402790) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615890572) (lf 9150368766067990708240) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231119008) (lf 131956428636256) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693605) (lf 1062970465587028060) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 111056043720752) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1062947375842918450) (lf 1204357)) (node (lf 1826959) (lf 138548129792016) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 8265105231896812109908) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032805) (lf 1098953083654012936) (lf 8121032805) (lf 8121032805))) (node (node (lf 10403029131) (lf 3293511) (lf 10403029131) (lf 10403029131)) (node (lf 7046897673) (lf 7896161310237346398232) (lf 7046897673) (lf 7046897673)) (node (lf 102158438020455122562727954) (lf 860280997248581652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17181843692) (lf 81370840072212) (lf 17181843692) (lf 17181843692))) (node (node (lf 5570453523) (lf 3178869) (lf 5570453523) (lf 5570453523)) (node (lf 16443220147) (lf 9297996778346138517550) (lf 16443220147) (lf 16443220147)) (node (lf 6510272597) (lf 1004403883113906214) (lf 6510272597) (lf 6510272597)) (node (lf 113643749955258445950943288) (lf 945857082320945188) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828750302635278484) (lf 1080969474624847936) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311931) (lf 116561118134336) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 1004413780731969604) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 6936777505910978658346) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 990893080071340088) (lf 1409392645)) (node (lf 10805780625) (lf 9298239956233342550032) (lf 10805780625) (lf 10805780625)) (node (lf 13289160840) (lf 9150593984532266614870) (lf 13289160840) (lf 13289160840)) (node (lf 9224444023324234301610) (lf 6936804508817045258248) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720907) (lf 3162451) (lf 86321394720907) (lf 86321394720907)) (node (lf 15906349227) (lf 9150666008041444212760) (lf 15906349227) (lf 15906349227)) (node (lf 1744981) (lf 1004423673115541524) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 7748515297854340235284) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187346) (lf 3359103) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 93696104730989123407757334) (lf 8855392014166615818286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 1004418177033715754) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 111056043720740) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 1008922871206674467) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 8855446067257749012544) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 1004418178912763974) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 909828284765110320) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617368583) (lf 3277107) (lf 9003002007648207601732) (lf 2617368583)) (node (lf 3691372583) (lf 9150368770466037219352) (lf 3691372583) (lf 3691372583)) (node (lf 1053955576127045770) (lf 1004393985495842824) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 7453151215494289850380) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 3244381) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971431) (lf 105563585773596) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433429) (lf 105015306240036) (lf 7852433429) (lf 7852433429)) (node (lf 16712114419) (lf 801731996492808228) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312389) (lf 963859940656201752) (lf 10537312389) (lf 10537312389)) (node (lf 3825655833) (lf 116560447045686) (lf 3825655833) (lf 3825655833)) (node (lf 53332555817045) (lf 115461539381296) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 6936741474914936373286) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 9150269686876188377104) (lf 121506572230797) (lf 121506572230797)) (node (lf 96716463925156082222497824) (lf 131955623329876) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925283) (lf 122610311200848) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 909834881834975280) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1677860873) (lf 3408193) (lf 1099008059235991656) (lf 1677860873)) (node (lf 7046750245) (lf 8265006119719660945432) (lf 7046750245) (lf 7046750245)) (node (lf 62128917192783) (lf 1004384090159480844) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 76972793659404) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 82209907429028706310520840) (lf 3260777) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1466419) (lf 8265096193911231774748) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 120959097602084) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147447) (lf 101158828245028) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 981884785264377910) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184537) (lf 116560715481146) (lf 136902151184537) (lf 136902151184537)) (node (lf 139103053766813) (lf 1004413779524010034) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131196) (lf 882796793409601574) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778267) (lf 8264979093723850162192) (lf 778267) (lf 778267)) (node (lf 680003) (lf 138554572243056) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 129757338239080) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 1098989367538040880) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 7748515317645549535288) (lf 1204359)) (node (lf 4362346525) (lf 7896161305839299887120) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 8265123246295321624660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 765686706665242632) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3260747) (lf 13624270987) (lf 13624270987)) (node (lf 10994520702000933650442) (lf 9150539907251877609496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 118211795902611) (lf 1004400583371014164) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 747678908983590932) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 3309941) (lf 14161191059) (lf 14161191059)) (node (lf 16443187349) (lf 8265006131814288850990) (lf 16443187349) (lf 16443187349)) (node (lf 6510272537) (lf 122606687223846) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284664) (lf 1098979471933243428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 131954281152576) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 1004423676336767044) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 1062942977796407338) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 9002893916859104002108) (lf 4630683653)) (node (lf 15100813457) (lf 85772107743256) (lf 15100813457) (lf 15100813457)) (node (lf 1605768) (lf 9150593986731289870426) (lf 1605768) (lf 1605768)) (node (lf 1639371844329750628) (lf 8117414143935113560072) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10537279629) (lf 3293523) (lf 10537279629) (lf 10537279629)) (node (lf 15839232170) (lf 7084333436405832597532) (lf 15839232170) (lf 15839232170)) (node (lf 5704933397) (lf 1062954525352886292) (lf 5704933397) (lf 5704933397)) (node (lf 66528306159701) (lf 990873288056635412) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321931657363) (lf 102265520676922) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 8855401021365870575662) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 1099000916034355242) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 6979977252) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025429) (lf 1008923975214694486) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091037) (lf 9298239982621621616704) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 122608834904134) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 101162049536048) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 1062958370959196230) (lf 10134560903)) (node (lf 100617059360903) (lf 8043600154838469885976) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 1004411577682149384) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 76969035464716) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3408225) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664227982) (lf 9150449837458353291292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 105015977410596) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 891803990382395428) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7822122132367603810436) (lf 819744752848519196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705081) (lf 8855392018564662329398) (lf 8120705081) (lf 8120705081)) (node (lf 51133398294557) (lf 6980100144) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 846767993437683750) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 85771570872336) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268019740704) (lf 123159664394326) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8929278100447367282850) (lf 1004423677276291154) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 107759119401008) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10268778631) (lf 3522881) (lf 10268778631) (lf 10268778631)) (node (lf 3825524745) (lf 113259898847256) (lf 3825524745) (lf 3825524745)) (node (lf 1513271053890756686) (lf 1004393985764278284) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722695729) (lf 846753701128798220) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79724190736521) (lf 3244397) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 8265105201110486532124) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 12818645028) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130775) (lf 111055640854564) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677893641) (lf 12483584058) (lf 1677893641) (lf 1677893641)) (node (lf 67624059232307) (lf 136351925076026) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053717661) (lf 1099000916571226162) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872510601273245884) (lf 8707773021182350671910) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319063) (lf 7822284257551779889168) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 9150539936938691559502) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 630578717843881992) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 129749620490288) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p32458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46e61e7870102da0d222d5c5790b5539d67558fcd038a39d2841c1b3210546de8d8868c9d6f12f426b84d31d6d12c61ff84b0a36b0f4406a8696a36705bc8d14f45843e0e54795c1a1039d207e440881e8327021c11b81929e531ce41c54e919e8a3ca474884c51e552a8e29385230a322a8a8d8c6610cbe177a8d7c3cf02da0d12492c927124929661b1835906be29628d6c0612357011404451a9821a220a829cebb097e414a531c3f1007e04e48ae840889631adc258435786ae298a8d3c1a9017607928d2c7c90c9a1dda8d1c59b0e0e109c28951a18b36422c8c887070a25467e11d8196896304a425850f78f9243dc8c685dea33b173c011826ca337165c11d87cb0b550e361e6838ca33307f4103819296ab12cc25681730a25211e439884686af0d741ab8b5494c7298c1a88a7aa32f047c2595195a31a46428c9c01f01114646030826ca31f16642cd84aca31b183430487aea3170a9c1c542f984960be25c2c22f03252c8e1768b2295f32be45c28395175946261ff811f0961461e39c838c9e8b3d1474984c11d293d1626d84c91e8946165d08aed072a2dfa87bc7c921ed460e3e683eaa3030ffc258517f9fda3fdc22f9000a2fb0f2c11c83b107d542a606383c70cae1f0423e910b0d1621268548848a2f7031c169438f879a0e3a8bcc3cd0e720e3a8bbc231017e042216fc3d105bd45d61e5823307cd45ce16d91718cda19a42ef440587e210128b7c249011a0a922d7c7d50b5d0fbe3ec83eea2db1e743c98724a2d705bc288509b87ea188c84d9164a2d300ec205516783fa081c0ca51658492024c152440b8bda102a445c8db1115458e08a803d0996431c8b0d0c10271202e46d880aa2bf0fc40e390cd21e64576446880d90e620328adc5cb0b9a1d0a845c60f211545661e587d904820faa8abc7d922ab09041f651538cae0f2417680c705a1454606a8108876f0edc8a7c7cd07d945363dc83daa297163c3e0847d0b49452611e83ec8eff02fc05d877f00ca00aa8a3c3f10bda101a8a2c5eb0e9e190a8a1d0a71059450634f84d7022604e417c913f821a201289ec7350f8e1eba89dc3fb0b3a166c2185115847e445289ac7d9226944e60bf84d7027144de04982a290a70aa41558458821b24ac4294107821a080408351358b2e09042d7419d81ae04120ccc19903fe0672899c15509fd1fb609484b4866b0f1c19a4079806a101c03c87ed110944c628b851f150143ee1e190faa25f00d4203512d87f6019c0708430a2570ce48455129805642441848348a24f026c22a512588fa11dc50550fd87861f0487e910b10ea448e49c8848a243163c2d281cd223f237c40cc933103144760b7819aa2371a2c88cd0a911491cd639a87330bbd445e11e911581aa042a135c24d04d5444e04d8456a1170934845511187960fba887c1a30a79443632b82e70d15442e32b825705a542d62ce80e12169442604d845888e30fec16f847100da10c2883c73b0942153a882c57722070efc3be51018b1e08b487d85a521ff21f4471c8e511c543f61e3835121f708b41ef41f9878e095c32b82d303f20cda87cc731034a0e1287bc65f0f5d43d62cb857b0b5507be2cc83cd0e821eba0f6c1ed03fa07ba879c4df022604ea878c35d06ae2d42877c60500b6107a876c23703351fb649687eca1d7199434950e9847e1f643224727891213d2391c7270f2a1c8a873c8ff106143962df88fb125623a2871c74d09ba1b3a870c2450072094a86fc61f0c7d43761228252a1b7188431f50d98e9e16ca404c22f032d1f9644487e5101204ea86bc4070c86434e44388ff924623fa41fd0d3107d435638581790691226644c90d39256220a868c1c70165433e0c58185043143362f8803f09be102a865c5d90b8a1042864c4cb022a04ea863c5f304a5431638581790a21430e09d90c1906642f648388088d2f199416f46458b2e16ba320c3fd217916ce32285b30c811a4634887970d2d42fe30f8642a17b18d40528456a177177c33886a90f5d42c60038005216142e608d8119043142de429892b122d42d63378470a1670f4416e507f8b3a19bc23a477f83aa076405d8219023241fa3bec77d0f261dfa83fc24d018600ac0ea81d920fd427e0048003213d42c634f82f8a15f05b41b38192a15b1674238489791b6225a855c7910d1624dc854c9391211223e49588988fbf1f7c44750a1800e001485048a187f22282777c6210c3e3bba853c92b107d4296448889aa13b188484e50a382de086245ec7e5117923ce00480010c0210723f1c7e311e542861be869f05f5215e3f2885691231f8c448509f8c3e112a84ec8fb0c85426e22587e98fd2211284cc899125623ea450c5fb09e6104216cc3d105b11fa63f488a0a12f2154420c9231081425647087ff92221ffa849c17302ee00aa848c17502e200aa318c59901ae034c01584a30a9e15343188456a11f05ac0b4802a87db0f2c1f6508d818e0ba407d508b80da09b2497c865127224ba1eec3c307b9288629285230a2e2a9a50fca251442147450f50898d0a1a0481c508795162fc428f8be2a10b080410481eaa1071e6c3c982ad071d413682686810cfa3f3a826cfd10d0a4132840d0811f5e1a1480b50818d0219f47d6507f80d2086283ec2eb05ea27ba83dc04b08213b1625d84cd1d8941e61f884d50809) (ReplayFast.packedGroup 6 0x492e06a9176a49308041078194a48f05b41a552458846177a921c06104d5237e46f85a4a48308d4322523f835a154291ec65508c548ee1048104a473068c2b092378e5614f291ac1b70e821542919c42108dd48c609881cea45f1084239922d8f4a144a915c2210b4948a610f92278f860f72912c80110f9488e06a90b2a44315f4906521f8f8a0f7290ec0d5240943fe3e283dd21fe169290dc16d032d48660648462a42f243c345491590fe245290ac23b0c89484e11f85aca4232064408520f847e1912906c2350b59482e32a868aa41316944718912a40f22943fd52058cca42ca901c66f21650b4e32e82d2a4032294232480381f6200c345481b8ffe206a8ffc8bd111147f6395853aa3f7083c0cd48df8eb6241c46f51f9a296425407d51f785063c1a8facf0b0d3a3c0a1f7c3cb07dd47ce11991109053017402f82188fcf1f9c41451f1847244428f1c1fb11dd476e07c86891007200c48a51c78cc611ca8d0c01d011146562f891d2a317198c346517b8842144a491c72b124545ce06480faa2c7198c34a515f9df617c4785514d807e474a8a0c66505b544e643688e6a26f1d642f5875aa25f0f448f150f7849a43da3bfc0490efd11c61e884708c6303443184b5587fe2d52894c3cf2251435e1f890d685bb093416e5121849a476a887c3d122e5442e1269194a203092c8a050fd8442448203cc3f100f107e617381f8a1e709348e350e3849a4682829ceb720a542a617990a8a18f00c489c509b85e243f2846c5eb21c541e6173910a94b30f0c88045ab8b2e16aa49ec093213510461fe841092770f248bd493987a2462a1abca5906ad24de1e1914c926709148b1440b87e2102a498c3f1225d24b601f915e9257188c89b485387fa214a491c591221d247601e90c6922317cc86e48e5807e43ca46dc6fd0e390f7e1e183de85a30f2416842a184920a82152c24905490a8e12482a291a708a484645a58b1e169220cc3f30831107e1f9841e866f0f1c19b42d387920b4a225c3f508950a7e124829e85f7092c17d43db87860f6a1ecc3c307b10f5e1e183d6880f0fc42034881807e41e2201c3f1080512561fb849488370fcc20d441d87e61072248c3f7092112661fb849889270fdc249453d8b2214f2231c59508c514e62c88538904b2204412487f910221fa436c88110d9218e440886290a3220442848039102200a0fdc8e503f52076472881c91532394454487391ca234a400c8e510010046439801090e321cc438483790e620da3fcc8730ff1216e439885a8fcf236c3f348d991b62362459c8db11651fde46d87f6917f236c45f490f9222243a453c911114d2136488884c920f24cc49848cd92662332433c93310cd23b649c88ec8fd724e43f548cb9272232a452c9391149219649c886490bb24e442e48f1920e2472464c907119121be483886e91af248c46b48b1924622c244ec92311391fce49187f2918b24b446248af925a22ba474c92b11d11f7649587dc916f24ac45b4791927a1e42477c93b0f2123b649b87908b7f23b42df48eb91d616fa474c8e90b7d20ae47885be905323bc2df41fb905207ea413c82703f5209641581fa904320940fd47eb904207ea008c7eb00211f9e3f380108fc31f8400847dd8fba0042129c2450bd6094a8f7c04d09de46fa1c2c3c507090e1e1e283868a77164429d44658b2a1192224c3f5089111361fa844c888f0fd4223449787ee125a762c4d51d8947161fc91c49e530f3479445af8b2e16ba8c1c3cb23050fbe12083eea32309348c8507b87f241ea8b5c59b22d5461e1e69186a32f0ffc8cb517d86e245f2895c60f2255452e115914aa1f71f1487d51658c4645928f6c23d22a1449e1fe91268fdb1adc3f6510987fa4422866c3f1219947ae2f790e0a1eb08d487a50f9878a43e2889c3fd222543be1f990eea197012c86551078b32441a34bc3d10d2d0b6e1e882da85c30f4417044758b3a11d22a5c5990a9546fe1fc841088b70ff422d445587fa1152229c3fd08a511be2ce846e88db167423644738b3a11ca1a3c3cf068d0d2e1e7834a869b0f3c1a644ad87fe12b21c8c3cd07210e2e1e6838a87130f341c4426d849a09b2134c24d04d109be126826e896b0ffc25a44af87fe12ba133c24d04cd14562cd85148a27166c28945118b3614421a2c3cf06890d261e78348861b094418642b3849e0aca218c3fb0861115e1fe845688b30ff422c44b387fe12ca286c59b0a19143e2cd850e87d30f2c1f443eb87960faa1f3c3cb07cd154e2cc85528a9f16642a7454d8b3215322a8c5990aa116a62cb85a88b4f165c2d345ad8b2e16b28dcc3fb237d46761b791b8a31f0ffc8c745dd8bba46721dbc233076d43162cd90c4a1ab0f3c86a48a1809a22828f4c6650d29479e085806504d5249e48b86cc9027249c40942dd84ce09b430482dca3cb0b6406e80d50111208e41181faa3c7047c85c916b2259478601f8408a3bf04ec8eed15d081120ee493883aa3b705bc8d0819490bf249c42f51d9a16e0be28e7d1cf0d99475e03b8e24a3ab08dc08551d38d9a474620491cf9116247a8e6c11314c5472e11c83eca393202c48f51c780ca46ec13551c58bf210428e1c23b03354706030806d087546fe036860f086146f612887390e660c328ddc0dd01b200aa204c3f10811008e2e7802304d5)) (q (ReplayFast.packedGroup 6 0x1e6c1e787a907964f029e1c595019e07ea3f0c8910fc14f061bc86e90e394efe34f939aa77b0f3c1e8826f8c1e01b413753bb8c5244229dcc71d210d439e2f790dd21ce42fa9dbc01d01854ed602085f527554ece2fa804121ba20d44458406a76320b441a8831111e1fdc47f844b015e11ec31f53afa55a073a9d6c5e9008212ec9d5d2a921b94ea63008418a74f024c311844ca74b222c20453a38b422f7a9d0c18102714e6e38884d70d99349638886cc9a2717ec9cd4cc79a4a344c663539f87322da29cec6ab0de14e6e276907aa733148424a5397879a0f3c9cac1290d6e0c329c9c6290ca14e4638986cca7034e04057509780060014152909705f54e3e3a28650a71b14fc2c4538ba39204e29c4c13923921b329c3c5e3270b19fc31f5383811a02ca8b7c62122dd4e063f98830a6ff17e49ba537d8c02015420f537b8d4a045c24a5379a1ba1b344788832a6ef17ec9bac047237d4dce34f86cc9a270a2468953718d56465a9b7c79b0f521c729b6c3cf07a24dae0308266a6d30f1439688eca6cf1f0c11482f524a94d9643f8790a6c7093c12682daa6c312ac28a535f8f9e1a3a358c6b50d614d76396875aa6b71aac19352dd805646ec96e53598c8a4d5e10090ac8b7f22f42df535582de06529a9c7950f4a1a3a9a8c23907cd4d3e3e386e10e414d363e88720a6970344069802aa69315ec3e8920c8103020403d802aa66b48941ef531583421cb41c25179875645e2955c70906993c9e3db85590b492dfe1d983ec96b308ac23c92aa90d31be40b383368bbb08f406a85dd262a42ca2eec23d25ea47b498880d5049e0a7404c933504aa2dfc05f80bd056a0e7c8ab83ed07ce1e541b883650bba422c5f88869156a3c9c849932c90d32ba45bd8b59150e0e6493d835b10be21a2793cf2715694d1e3ca93369e4f144c9964e439e4e390c1438fd0a5c720dc4154b7fa68e08840dd934506e208f497a8b7f23da0a740549311073e4c6c54692e314d14d1e9a28371047a4bd45bf91ed017e28fa728d00f1ca20a1c7a75345847a4ca29a1c28b1e0d4cc62fa8408a5eb0dcc3e9911096ff14a499891ed053a02a405f839f15da4bd41138b7f25c706841cc92e324f54d069a08293050a3d3a9a0cf09051a403a99fd33d267e3c6c1438fbea67f0a541478ef6a67b389471d82891c114cee1d692a2a66308f4998836526514ce6294851f18794cde848802b05fe0d2299ac2df262b1e5c98a533386060e32998d1ed01aa08f41d683ed0f2e0b7c88b83cb0f32010c2ee824f01320184015812321161f4c3ca93110a52147c2868c3ca65f424c289532d8a4230e21adc35b02c64cae37b8336a6530eb41f353278a42149c60b520b8c32482a992c1790a294c8e2ac8a4ca643069c0f2531f8a52421a091c1270246086298ec4a30b0d4c6e5468567147d4c660a4802aa62f496c0b68315032d4c561d683eca6272fc4543852717a94c461d8914ea61f06ac1d281e4a61b08d42bd85a8a56b037c33192b4a6172aec2ac8aaca61311dc5e653078cde0384239486790ce21da90fc22d243d4c1650a8bf108fa2fd2981c22922a61f0c891887507bd4b8e97181d0a3b7425407c48618f8208ac8ed433582ce1be40fd886106694c0606e825f05bd050e0a1815300554bfe24d8510a5db19bc97652fd8fb216b297dc72b0eb54be697181cea5ef2fc497ac56715d94bce45388e0a5e305e4289486390c61e4246fc7b711bd4bbe8dd82dea5db038416f52eb835607a2974c1b10431481e90380faa5cf1e4c3cb855125cb0824856481b81f6206c0e752e3903a21aa970c5e7080d4b7e40f8758a5bb0aa485952db82de45ea96cc2090aa14b5e16f820f069549fe24d90c48fe322443f8439f873e49fa96ac2a72407038490152d3815e4b463fc888ca59f102477d52cd83da42140f592cd020949de11a9276a59b011403e81a8a597012c8e252c9808a20a401552c790520222962c20902154b0e11f85aea583109423752bfa11610f287fc22d21fd4af60688108a57706dc1c652b9847e4ade3e58644a56b109423952b3884210d2958c5c322114abe1ee81d1255b207443e52ab819203e2954d26b0811476e32a80c923b54a9e22090b4a50b0804322527fa50a0a9c1f681fd040249fa952c79f24514a8e3eb9148a4431f2c9105279834249e20d4c1a7035200aa950c16f0a2549e61cc9278a29f08f48a7529f8826119294ec7950f3a1dea94dc0b30c861fe448252998e061eba358c6b10f5d4a5e11992958fae0fb2168c65d05a14a4e117819aa5231cdc2b7877aa51f1f7441690dca51b031c32b91daa5170a9c914820922f14a261cd87b907b94a1e2b387b70b494a1615387930f2e0e3c1049228a507238448787ff11ba448c17980c70cae4434940c93b050603ea93fd22924fb1e7c1c7527b834249e63968386a4ef1f542d650a38b36428a93ac7b924e149ce3eb8694a4e30f74937c75b24db241c43b414b829604fc015526b906e2232934d1230ff5499e848834aa4cb1d042a952638c96177a930c0bd017200aa92fc5530aa2126c2c5525d88fa0bd487f525b82da0d2290cc6552431496617480c724a9495e02480c2a4ab0f7491280f8a4a7034c08549358cae0bac49a525181aa48a615390b2926b48a448a8688903f207c49a524f81ae042a926d08f0329) (ReplayFast.packedGroup 6 0x335c096832904b606ec01f811309aa04ec40290bd021a22244608ccb06fa0bec2da840890570bec42d882a84b7135412d4abd8f7e0f7a12dc11319be331c1e683d11182332c1be825b0d4a33c466882cb162a2af427181c919ed1e8e31c82be84b7337c08988c119960df401f83f1198e091c1e683cf07a20bec42c885510b6202c42087a30276459467881c919d233dc29f84e3277644245a68b151a0a187412d85ed10552306a0c94231a0a18742f694028f47337c44688c1092e1e8c55f840b1a092afe298876d277633dc2998ce88f47331c1e683d10796102c6829419199633441be82cb162e2af41cd8b1087832114670820b19b6335c3d1831b063a3244685869f0be200fc1c983f118f2313466382bb056a34146658cd10c420b2c592908d0782223420443c18226331c1e0880d108e216c02b813b02720a8417c81a10436058c55f4b25807e474255fc7eb102e0742048d1d10d9d015e123809100ae00423d1c31b063a324426f8d0a841731e410593f319ae331c1978abf0f46077c1908cdf079a0f3c1e58ac9958e2d441ca8b4a957f134c68547a3899a33da105ccd7198e0cbc63c87a304162afc2da85ed0be234146858b4f16922d846488b25159233c4278811719ee153c17c93bb10b233a445f8533092d2d86089803f027244fc17c4b49a832332c663832f079a0f3c1e5836116c22d225a7d41919962d3c5b0c37d0576337a5a7c3cd079e2d3c3748b4c957f335c663832f18f20f341e783cb157e32446f3817b16ce2d4c5a6836116c233b419086e319be0e5c5b14ced99ae331c1978049069e342c192869f0d9a077448b815f021a043c17c4b6799ae2afc6488cc7065e4aa46858d6d19e22d9c6764d6d8d3e331c19781171ad94aa6663832f09d633c408b93909bcf3244663832f1bce045c6788ced164a4aa45b3cd0b069e1e6c10183cf0f52139467b85ad0e421c4c2d08b669bcf3244663832f1bce342c9c88ac89bcf331c1978de6a72313ac67886a505f246a420152a9869e1e6c1e787a91592342c390871316c1477e17c93a510b12b261e683cf07962b226f3c69f1adb0be4086891727212c961e683cf079613ac564cb5314ba2d34190814d19be0e545644abf98f233446768cd7198e0cbc3d6879b079e2afc68286930d022d6a55fc12d069e0aec1914845a72e35b46f38ce118f233c44228d0b06320c4c18b8c9119b6337c95484c92732332c8ef8cd1198e0f341e883cb05960f545888b1b157e0e643768b24a3bf324401f81bb23bd500e01f83cd079610244468887101a23fc09d8643273f0e6c9cf5399807e0f341e5941928463414668861d07aa10244468887101a23fc09d939f0c8521166b693971bce31e46708845280632441e683cf061a043c67884c70d3a5034366803f273222242045399807e42f445e93990271503601f84c723a121169cb8cf1098e1a742e99423199650ac682940d108a1b3c48b88b7092e14c48848ce90126188ca144845a72e33c426385d32846332c18385d9198e0f341e88cd105760b2c66f875119ee21140498ce9277650bc1cb839b162a15d455e542f879a0f441e58b1116360e642ba8abe908b331c16583f104a2091c1e683d1079621145888399157e077c05d80c1192200ac01f813b009e1f744024845998e0b2c1ea83970736336c14f8311108a3244405803f02755036a068c91062250b666d942d198d50a685394231996331ca1482a2a857174ca118ccb0c424e5c67884c70d3a50ac648831519be246e3a786cf123623fc8a2542ba72e33c4263869d2856247c3678cc70e9e337c1878cdb285b09e4668542b91164332a14c2cb19a1379e6b68ce10bce33fa6b6ccc71ada17d42f98dab0626379a9d0c4bf2741509e00b802501855096204940fa1a618fa6b6ccc704e635b2954c10f281d35b6a108d6d198e09c464c8cc704e24aa46b383131a814aa6663827100824e5c86e92a91aad5086a108da0a5531a742658115105a20d441988b7101623c424a81390a421b326b6ccc7062235b46f3c2731b0135b61888319272e0bdc6f38d6d00824aa44884d6d998e09cc6b65423879a0f449f64de789a612ec6f3542184ee331aa0fc8351116507626a8408a8370b2c6a45419879a0f4431593eca82f14cc22654158166158485f50a588be112a84bc37d212d23ce22f909f214a23ca50dc69502121a140778a1aa82742942255383908a1fdc9c14d8b8e1e0de26b6cd8b063235b2a08c3cd07a2502aa07c115079a0f3c9cb830d0d5a379aa06c113022a335c9cb8cf0a8170b1c15e862b056550262e58650a80f0eec32854058bee1bc42e98650a8070f341e79401823a0c329ffc71117b14ff61a88b60a7f718a488953f98bee1db437853f78dda19429fac8890d3e23c436653f389aa32429f8c4df23994fbe355811f09d646029f6c09905654fae0f182bea7d3023405753bd8c6a02941594cc7998e0f3c1e893bd04cd4f9e9ea8bdf263e2a0a9deccc700c24ef421e53e5a7aa2a0c9f1c52917bd4f860778a12a7bf188c22553dd802646fa9edc2f505da2c629ecc017237d4f5e4fe89e505d6284a9eac501210e14742908a86a7a714cc57353d182264efc8e490c6a77f17949df53cf822604e29e6c41f092a4f2e45e8894a79305540ca53c78a4214a451353c59456275c28f8a30a783))) (q (q (ReplayFast.packedGroup 6 0x290e85e8889110103360668745148643f42cb85990b02161c25b81bb155e13b427884e31b4a32f46f1803f110204549cd4a918b2e167454840cd952603346ec52af8b32167422a8453002a170c8df40cd8f561e642cb868d019a2a1c6c5c477151103362ce8a7e8197032c06687dc8d8f23c43634a93951a290c3b68d8a95232a4428e8a929b1743f4557c7990b2e1e9c38e93d494bf166c2cc803f0be243344468889101a23c409c86cf021e045434c84b51bc5291617a932294872abc6f685970b32290c5228a5f040a08346c5831f03d1362e557831d14bd1d5e9368756955f2abc65e8dfb1bda165c2cc8a43148a297c0ad831b1b4e364c6f1875109862a82557cdfb1bda165c2cc8a43148a06ec52f8205041a04b426e81e9061e0ebc6bd8d0302261a7c01e85f302662014405810d123e0be4366832d1b1529d62cd85991b01290e52f8ded0f421e64102820d14ea2abc3bc831f03d2290a557c745061e1dbc18d8d7b1bf632f468181130d3e13742f9803d02722a668e486ce94eb1e843cc8a6b8ef60c743ba4a4b840a08342cc8aad0ab6155c5258a9f077a29860ad81e894bf37b43cc8a5f14c21e843bc83bd14d61664542855b147d29ae2cb8a8694c337b42cb8a61150e29962ac8a8c94c316645424a5f9bda165c2cc8a5f148629165228a611556159c5574a618ab6158455a4a438b2e166437686db231e378c25c8a991536156c5214a5f9b1237b43d082130f32081410687a70b32297c6c983eb03d607a40ad83191b4e0d241c68de314c21dec9dd8dcf097214cc54c4a618b32298453a8a6b072e2aba52fc2130b2e1e9c2cc83bd062e0ebc1a48a611556297c53a8aaf06aa158c55686e9153129862cb859914ca2ad453b8a610aba0d5454d86e9156529962ac855714fa299455083550dd24c2a954c5031b7d0b4606782d09433166c2ce92af1432300c954847914514e963d0879923de078445085f90eed4e6e8ae8134a733231444250fda1fa1eac3cc8694a72f114c6e753918b36283c2cd859d24764cc623c8bc4a477165c2cd8bdea1fb165c2cd859d266243f46ec9125180211ec51350fda1fa16642cd8bdca1fb165c2cd8bdf2662166c2ce90fd08ee2f1287ed23b0426081404390fd03294e3e26f84c91bf6379c6f150fda4764cc43e0859b271e43f42ab855b17a2053c57250fd815204b42cd8ded03be2b940d190fca71f4aa491d53318b362f82954c217040a4aa2992c3bf0ef54c8e3e18655045211ec90bd21707bd286610b859b040a167423b847d25522862957c2170b2e166c102859d180230d423d8a272553021c08252718f860f6290bd21710f548ee2cd8a82a2c349b43ac513f896e12ec6d38c88a187047c25a50b18eda16026d3c59b0b32369a6f3c6ab231d36ae0f285829b4f047c2574d8187fe1fb26b7c1e10b0935b619682f8990b32148dc8c7e9a8716642ce8d318c52114a685c5970b321dcc2c04d058e8206dc1c74a6787360e645334cf78be2245c48f810d111642c42044cf18f721cac9384ced8c3e33a62f694248d471a8c39682fa99c308e41bb911099bf0e9c8c34a45948a4c8c5234cdb8f9e1c9266bc1fd2475332e9e393c4998717949cd4cbf8ce64e3a65cc08f282d32962dd84969943023c30f93b0993b42f43fa4c99916e201245fc8bf10b1211e311808d089a228c42387f905460b940574c91891215546484c978e2214aa648c54b0a662f4a640c1c52186437263cc62908ad31d6540852917a93136122891c96cf172c1354b638c6a11625b0c3bf058d2d3e14a8f0a969b0b0416383a305652d2e04780ae9693187c33e863e9677023c30f844a964b0ce41364b17a2c247aa58ac80d02712c463ce879515871bac3bb4abf8e164c9252ec43100c610fa527c2ad03660e22422c11705f6211486e4929807a0df408982a51086429c42b882d05f616d486e485b80824cc2420c4b72755096e048884104b612dc9da4841a842024212dc09104b6216c420491b85f22116086882c9083320415a8d31108a35bc65281130726331c12383d10796293c494891b14ba2c6c18e8dab05760ee41dd891d1b4e2b0c59d882d043e1d34086884094bb0ad4698941b198d24a615a8d31194a331c1088203079e0f4426b8928949f0ad46988ca5198e084410183cf07a21a7c494cdab063a36040cb8d49065e06041658a4e92373294663821104060f3c6c08197065e246a42dc25b10b6024248dc18114b9230694487eb10e9216e9da84d510b6134c661485b998e0c741398ca090ab087c957484185f20bec197838103a24ab449b42a1822e0a821e0c04121b90a86352849684b7024412d8cc704e2350a12dc09104b6320463a829f808217d4a0f90dc84b702444229421008217d486e88351116096ca0e8c9c84b701042fa90dd106223fc416810d214e4ed426a825b192e5064a118cbf0c3a32649c28cb884b70df412d82a1053e16ec00782fa84b7331c1658c98841721fc4944091908a338463c820b0782337c66d8cd704b6324418f8d0b0be21a7c269809119965064a118d050c3a246a048ccdb063e342c269869f0be2337c1be8841000a045c6788091079a0f2c3a88cf703be1394567839b16d521061be869f05f6216442a810d117e210448b86cf0e9e1d446828cf722ca33a49dd85310a7e125c678425b99be) (ReplayFast.packedGroup 6 0x16641ff87ed1af6033465e803f09b6044c3facb150815033658280cc80f31fd403c8de309ca310c65e40798fde373c54980931a7a093c0478c8d0116002c3fa84fd098636942f680cd21fa309465e814f02a6140c6df83fb0286018c636807901853096549800f00063094446880d0fea12dc09c4a93984a220c44787f5096e13f43f78dcf0c3e11346208cbd18862a4c6f14c438986369401f8c25111a20343fa84b70b3616641ff87ed279e35ea549ca931bb1310698587f4984b1fd425b84fd098636942f68402952713f42618da50bda43f4247848d152631b461288830805309627e84c31b4a17b43f78dcf0c3e0fd42cd859d111e112c22f8dbf2372018c694913b048e17fc4744a9389fa130c6d285ed0fde373c30f83f50b36167401a89311106223c225845f1b7e46e4694824700a61f723fac4fd0986369431c90fd0f421e642cb85990b02160c0dd87f5191a077c0f18cbd0eee00fc9c78de708162f4c6f1888d091e203409a47f58b32165c2c1858109fa130c6d285ed0fde373c30f8639011e00ec54944c38b2e166462084c30b02160c9d287f48fe71e843cc85970b3216042c181e30eed130e620908d1bc61fcc6fd84fd0c721fbc6e787a10f3216646f68775098614cc3a68c24988342346f187f31bf613f431c87ef1b9e43f43d087990b2e1e9c2cc871d0fea13bc6f687750a661d34621851d18811fd63fa908d89fa1fcc6fd85eb07f21fbc6e7861f07ea033487e82130b3608142cc87ed100e35ec65e824b0d3e044c85884b709c237b40ca908d0866245c48f8dbf111e23a44058415213e04e2858c5990b3612bc8c78d0b8b8a4f623f9c7f31bc62a662738de68fe7033487e8213040a140c6df84331142065227ec0cd21fa084c10287f309fa2a646858da49533100427e87f3096e37dc06690fd0426166c1028599153232f40ca803f1ac20ffc3f68d7b02264ec26b0c5f70f561e646f184f70a061db46df80632276172c34a865095334c2c3f944fd8fe603340aa8dfb09fa37b454c8da50be21fcc25b859b0b3232f46b083ff0fda47346bd4d6189fa37b454c84fb0fe52a663f98df7278e13843fad0d11bc513f63f78dcf019a084c2cb82050b3a13f46d287f5032a10cc6ec8dbf14bf168422f8bc88feb358427ec5550fe6033420081551b4a37ec25b859b0b3232f427e803f219a0ffc3f6888d1af620349e747f38fe632346fb859b0b32297c6f183ff0fda369c257918f1bce35ec65e8017021e1a642e28dfb0fea37b426e91bf1b4a17c453147f58b2e166496587f50b02160c6d28745037617c436791c911c9297e3f98c8d1bee165c2cc8a5f1bf61a748588ded259616042c18da50e8a06ec0ef85f1098e32f401f8a99027942c652f8dfb0fde373c87e853309864f1252fcdf70fde373c2cb859914be37b429984b9183e16846ec4a5f8b2e166485847f39bee1fbc6e785990fe6297c6f693f31b4a4e6c6f38de30a6613045e9539ba7e6369401d8a5f1bda166c2cc84b72806378c1ff87ed09d635ec65e8113038e4e6c09a5403819a297c9f98155091213da9f9c0cd21fa084c10293f31a17139c2798d0b1bc54fce52f85f70fde373c6f680a90b3608141068599237e228400b8cbd03ce12bc0e393d31bc5297e2cb85990eda297c6d284ed0b01297e5818cbd006e1db452f84b709c6378c08a93b182724e6e85e888908092c0e3b685970b3213c42c047f39bee37ec3f98ded16064ec46d38de3278e3694263939aa78f17e48f753c58b2e166460f87990f4e1c7428e8c22a7632c0c985c15501992c0e6fd859b0b3232f401b87f516064c2c1ff87ed09c235ec6d28113162a4332985cb031bc613ec868c0cd21fa084c1028d0ba6160652581c0a90b2e081410685990b06342c0f247f58b36166425b84df099636946f191c5002e12ba3f9cdfb0fde373c0478df70fe634f49d88b03197a071c05987f5217a4342581d3b10fde373c6fd808f160636942f884d9081222343fc80b303960adc6c953b1806e00ec65e8d6196063692582c1551b4d2c0e3f78dcf21fa201c6f185330f32165c3d385990e3a2f9c2cc851d17d5211e2cb859916061474582480789d2369a3f9cdfb0fde373c3f9880721a232f442380391a05211e9d88de30a66211c6b050d1806e071c26e813c8fe7188c04787f3113a32e46f193b1197a00dc86853b19b4e13a425b8da52737340c01d85f127550f0693583c08fdf1fbc6f184538b3616642ce845508a600942e984b4962b2c5444647ef8b3216743f79127191901e60728078a553166c2ce8a5d25514a6e2cb85990b0d1fbe9918d430152340c3f782c495271d146fb81bb2535297e2cb85990b011fbe0668a5f197a05346a18df70bde4c8c69e808d0c422a4c3f787f9214e2414151863f05ce3582991c5990b3a029431a845a952700e46a18df727d22a4c6d2932318da03b46ec5323a1fa4c2e28184331b7d2a4e1fb85970b322a4c25b84c1098e37b46fd8aaf8ee21612549c08d0c4245a444190a705460b946b04a5f94be350c6fb4a5f94be00dc08a812d07ee033487e8213040a065428184bf1b7e04d485e8433111245a46d24a5f8b2e16640dd81c7038a37b46c98a5f1bf61dc42c34a5f838e37b40dd812d019a43f4109820509962a4c0ca85031b7e10cc52f8da49527165c2cc87450b0d)) (q (ReplayFast.packedGroup 6 0x166426c8409111223c439384f5184630a42ac86d08e4f13642f3859b0b32047c25a86990d9905f602980790b3616646f985e502fa12dc3f287f51b3e1c9c6ef83ff0fda35e434f871123a51c9e029817d0e4e1fd603c8df30f321e9c4038ddf0e3a1c442cd859d0fde140c6dd91b90866348c1418c688fdf166c5f147e5896e051c0008005007600bc6cf8c69100e10cc6ef8dbb0d3a140c9e644c1809a47120becda71bbe37cc03c87990f4e1c7425e93fe828f166c2ce86030c02348c8dc8dba80a701e402987e511421fd40be8d9f007601e42f38de71bbe023c1fa859b0b3216742608bd117a62f0c4cd8409091a123c22188830fba23a40278417028d13066f384bb1bbd05f63fa87a11082179c26084cd02f9125e2cb85990abe125a0becde7015205f43f78de48983130464848419bce02a43d08597040a08342cc8d9b0a6632445f385630aca2fb457383bf03d51fd66f380a91b92372c6cb84c10fea37443f7c597040a08342cc8bd317aa15642ad8bdb0fde2b8a3facde71b92372c6cb84c10f421e642cb85990c722f4c5ea85590ab62f6c9928ae28fdf1dbc0f547e59bce02a4102820d0b3232dc65681e7196614cc3f284b915e91f966568cb71bce32cc29987a11922165c2cc84978aca2f9a029c07900a632dc24b8cac8d470a2464d4497811e12dc35188b7192617a401c84f3106a1fdc44580b30812072c6538ca309ce0c5c6598497193d1a8e4168c9309e717a487044978a660a821e0c7e30c3505f601d840911062234443888f0ff223fc24b405380f212dc27984eb02fa0f04046824900a6377c6e58d9f07ee188c2f3803b0812220c44688b7063235e408b86a5092a00444748503009e051e2ff913b1b75014e03c84b709e613ac0be83c1011a0924054820d042e029c3518dc91b2e179c01d84091106223445b87e50b76014c18c8d7680a713ac6e483f7096e165c2cd859d022e0a8424a80110a06013c6d8913b07f646e42e881431a3a014c63080450056371c0a393d50b421b84574856117e51f9645b83f7011a092418c8d77022e1a9424a801111d2140c02785ff227636c2351c6230fca366c29986a28fcb188c2f3803b0812220c4478cb9081733d41448d58878334cc69a8d371a72179c01d85330812220c45b82a1063234ba0bec4eb09e612dc1e0840b02fa366c6cb8d9f0a66187c351ccb9113e22f415083191ae105f603c86a319f60fc40be91688d470fc48b4888711fe22343fc8883111e00ec03c85e3092e33ac302c2891aa1125e047861f089a023ca0a440b80f237446f88de51b5214cc2f3803b0812220c45b82a1063235f21e0c4eb09e612dc03c83c119ca33ec67a8ceb0bce00ec2048533110622dc150831919b10f0603c82b7096e13cc27580a90b360814106859903d60f046cd8d971b3e363c29981cb15fa1ba442343c1807217a49d5417d8bd20f0203cc40b1b4a340c2fa8079191a00ec420817c86b71f9420240cd8b32167489340cb900a04ea03cc17d0c0a37b41ad86a3247616742cc91271b9e15fc2058da5019a13c465e803f09c6378c25b8079189e166c2c6849717ba2f944d08bc5110614dc06546a38b3a16640be86051bda449c6e78079019a13c465e817f18da102c6d2803f09c6378c1f884b70b2e147c2818d611b7e37dc031913b0bda187c2ff8409134e2f9c441848d11d10d6e0be80cd00f205ec2cb86a30dc24f541ad46a38c0a4a6c6f646a18b2e16643b685868c0b181403c8497111a20342aa840b1b4a05f425b859b0b3232f427b803f03020ffc3f68d891af6044c3508d93039204ea350c31d019918160be80cd00f205ec1098799040a1e9c1908319063e1ba46c483eb06920d5a24bc40b1b4a05f425b84970809102e0be80cd09ce378c03c84f3197a05fc63684331b7e140c2768ded0b2e166c9d18dd882fb03340be8da50bf622848df804b081513f627e85970b36306c28f8c2889fb165c2cd84c38a524c9a205cc8d0986364c0668de71bc601e42cb859b040a083465e81e5038a12fc20544db9a26165c102820d0b3222846d544c3898637b4066817d1b4a136c4508cbc89b703340be8da51bce378c03c85970b3613140bf8c6d086636fc2818dd90b42305a261c0cd0b2e1664230c7710b0105f60668de71bc612ec230817d092f010468144618bea340a205caf30a3e2bda02dc05b0c0a10720bec409110610040668de71bc60fdc2cb859b0b3216740be8c1f182e2ff44db848d2552172c2ff88e908864e5a0bec0790b2e166c2cc851f182a102c60e85590b0237b2065c72b0f6e147c11388b707ee04540be849501961a8441288e70f221184793440b80f2147c2cd852918361b8c066435b82f6165c2cd840a819b03341ad440ba63e2f7a066c0790b2e166c066435b80f205ec3cc85970b361e9c9dc40cd8a424f8a02bc69f101a17c41f888e502261b3c366821b03461a8c17d82f90ac214ec1cc8163119e235442f886d104a0d6c02b927a80f31fbc6e784fd0c3e130c6d280791bda03346f1853309821fd426d8dfb0d3a125c0078005089a226420544db819a378c03c8ded0fde373c29984c31b4a130427e87f5054235ec26d831919791fd630f88bb117a2274444844d0006102a26dc4c31b4a01e46f680cd1bc6130427e803f022a1fd2066c0791bda13f42618da50b36) (q (ReplayFast.packedGroup 6 0x206a393c6010c0603a44208711097216c42dc859b0b320ffc3f6853700a6107c403881b0d8d14de300860301d2210438884b90b6216e43668917021a17fc0bf87f50a6e1b1c2198d1b1aea46440898d6c8a6f1c442d885b9229903a625c86010c0616c42dc85ff0b36166429b881707fe1fb40748de709ce1aac39386c7096a00fc087801f0812298c89d888302fe346c62f8d75021a2412467c03d027114de467848909721a8c30086030b6216e42ff8213041a0c7c189831d083e1c9c095803d022a14dc09c8805021a0a3c3fa84331a3635d4482cd6d232114de01e83f90f56085c0bf87f50866011c68d8d91049a01849218c81005614dc04c90b2919f1b1c9d6841e90db077c2c144b98c02180c25b886d1082379c25c881709761b1a436c6010c0612f426784d7102e051c4238052897312dc30086031bce205c25f84b90002051c68985368d47180c30086a3051a107a40dc04123a5205e2cd859d1a4246e46db47f58b36167462f91b918ad1a8e2cd859d1b0a46e468b45bd8512353a29bc59b0b3a3212245c277051e315a20fc59b0b3a1fd2197c249059624aa074c4eb1b4d014e64986a300f100be2718de68013435c3a28816800f22343fc93e8800300046a18001264602a4160400180f200041448053065e0004003803900f217a41228d511aca47ac30f808f108e233c25b84ef09e2266a003c03900f217a49e380071a9a101c446883709e5001e14480788003014c19780e90076206c03c87ab0f321a3c4238d0919ea00042f1803b0012000c003859b1b2e3534363861f0cfe4e1447d888f11d2113434e848d091636bc2788c188003178c01780010b2e166c6758cd518aa187c33f8433270a339c3008503083e30d2074c0e91a12014c19793c70b7a339466a80790bca211c67a8ceb098e023c204853719dd016e22f805a90374f1c67248178b2e16642c08587096e06ec20492d1016516f6074832f00a634242de8b031ad516f6029832f01d234242de8b031ba516f62de93c7160636ba2dec08f00f2179c5818ddb080e14de07792d281d30cbc02980e90c7202a4687886d058d03a6029832f01d233ac03c85e30b2e166430f85370ff224143219145270a1d146b78d468a6f023c2cb8599016606ec2c140e980f2014c19784b709de03a42f185b70b7a187c6a88d970cfe45a438883c187822212074c053065e13bc25b80790bc6211c0748dc91aa2365c1fb867f281e45a2074c7a70d761e64029832f0e3a13bc25b87ab0c721a3c03c85e3108e15541fa808f1342101c676881b11062234443867d0cfe19d4038888f0ff223fc6ac8b3b089a2d2c05991450a6e0324074843b039e104c90088169343178c6cd86c71a9a1a7438893850cfe23ec4e488e89037023c2f1840719da220c44688870cfa19fc44787f911fe356459d844d169602cc8a285370192087440d499b87ea20b441a888b0812366c6d786c70d3a23a2493c5e31bb62104473cb4908be23ec4478b3a919f165c2cc883510621fdc47f80b30c8622f60dd87450b09227e2818a8e90db07842cb859909e22aba423c4e51b4d1fd630186010fcb33248dc8ce689b71fe4059432f995a0cbc657845f195e02a403c87ab042e1e64102859d1436326a230c5970b3213b423084da883f23ec47e87df0fc6107c28e861a865f01e4655859d0b3646e464a8277192505f618e872480a702a4102820d00a605f465b81e7065d1c9e2cd859d0c06180464a91b919550cbe66280790f32165c3d3871d0e221fd4576855b17e105f6029817d065e1c9c3f288070f321e9c2cc871d029e211c29984b91845211e6f484cf17b1053e2cb859b0fea421c5f8814f0ab62bb23fac59917d51f960be8053065e1c9c40380790e22165c2cc8de90a662f9c2cd85990a3a2f72393c0791ba61f9438887268fcb1e643d3871c8e4f165c6e385a117e11b1e2cd859d0c06180468c91b91b290cbe0be805300f21e643d3871d0d8e365c6d784cf0e221c9c3f28d190fea346410985970b361e9c2cc8c23186630fc4e184f50a3e1fb45568d71069a063c5b2832f1b051fd630182470e22133c2f283f50a66366c6d387f5108e1a6443647e59b5e1c4426785e507ea166c2cc859d2372365430087e50a66366c1ff87ed1b4e1fd46b888470d32092c436c8e9124d1f9610985970b361e9c2cc8c23186630fc4e184f50a3e1fb43fa8aad0b9a063c1a491908e4f01e42cd859d18ba0a0c68c91b908751b1e3d380530f321c740be80790fca1c4436387268fcb01e43f286030c0221023f2c0790076179c26684091106223c6e987e50fbe0fc43d387990e3a1eac2cd85990e4e1c546c6886d023e1fd42e6889f07fe1fb42ed84131afe092c47488bd1a5a470421d804525ba490a45ec4130b2e1664877805b0a3a14842218aab031e10ea44fc59b0b3a29746e2486d8b2e166c2cc84f51bd214cc60f851d18291b1e01d85e70b2e16642dc86030c02210443684d909ea10246118c2911121564363486d8076369c25b91d29083166c2ce8d2d23723712393c03b0bce0fc42cd85990e4e374c26684091106223c3f2884107fe1fb46d38d7f049623a45f588478b2e166c2ce8443181a30142ad851f15e2053c54848418b3213d46f4853318451fd62cd859921851f962cd85990b761a6465c90c31bd11c9e01d85e70b2e) (ReplayFast.packedGroup 6 0x3cfc1438e4a9a9f217c19b4c198a3e30626a3c40d0dde17f269fc0d723a934f621086709a7342441a48d37824a086269ac74711d934ce0bc834a9a5f1bac2fe40f5a12a03d249bc21f073624da466c8cd10ed2b0e3cf87971585074e2b38c0d223e074a696c4df276934ae8dc912d05b134a66228ab71877147c61d4d238526348613c8ee69a3f4224818867f205d29e61b18a789a3b01a41364d1ba3520be268ccbf50a3a2f82685cd0b156e30ac2928c449a2f29ec5dc852517593456036826a9a23381413e8e12997b01a465e4d0b9a162ac42918a9c9a1714a42938c269a0719fc8284ce78f2e1e943924ce180c2017c1a64cc9a11610da65ec33f04d932e665e8681197132f67a786851e8132e633f8f3e996f1a7c08991de8e5f1cbc2264cb3841e040a05ac23d222102c63cb87a50e39000e05a8003016132be0d5838c995b035416c4cab85ae19c2652c0d5194708c40854c9f8462079264dc03f09be325634f919499231a7c08982fa991f187c634400f8276003c0594c8d8462040a644c11305f132160c880889903069c095477f849a1dfa238d12d08e118c61048630908b1a944224b1780722c5a63fd36325b90cd62c9833498e70bb49464c6d845249525aad18f16a917662ec912898d317b486b44298e0610a2632c03b080d318601c8c8090c311ec4304c5f86ce4c5a49ac7c312693176114925898b74db488549279546249a482c22b1209315e2f391e09693178c5a44c4f87924f0a621c2f526053106115925c987f0f2483c4b038bea2c0a393c4b70e4d3096381936098470e6498a4c15843e4a22606c221250d2ff611d911c96ff1f2c2d54b6587e245a2495c24912552c561ac86f703f113ae2759370960b1f348be4009801234a2581c041080d2bf60fe82090211006e00c801b23612bde4f98b7b08f22dd257ad33f050a0a4c7094af38be21022559c53f08b110a62ed85d9212600ac2148512955f08c49664aad8e164bc2119c23316fd297e2ba8a5e87530ea4555c2a71a092a662b892769527026404a90b295231694979846494bf126c52cc1ad0a9d292e11a85a8944318b422d4a1b80ce08624e4c291052e4d0a4e3c36904d1270e663827704e6361a4dbccc704ea09c462d49598b3a035c10c495792ae25642ef49a7843e08a411289cc93431c3c9f2499b9382147c4e3492794422acc510851b186d247631a80a50aee116248bc6670bbd241617680c708fa476c8a548e78f8a2962420c0c908f61954232481b84824bf240bc6ad0de1201e3e3871c8feb166497447f38fa633823f7c23f02111fb637487228e4f12fc26b84d51b5e379c6cd458588be2f2a257cd0b095d14ce6e993231a7d0be634f82f8842f161454c8727042e11846ef42178e4e107c29985850a06118410b82051bae04249c84727883e14cc2c285970b36081410685550e4e140c45081e70fda2f7c2cd85990ab62f723f6c59b15c91c9e2aa85330b0a2a64102820d1912000409681e7038e165c3938dd48a67161454c841f0b2e16740668d130fda14cc6e48a5f1ba914ce54c8d130fda03342cd85990a061fbc6e3853317b91fbe2cb859b27451fb60668ddf1b96140c2cd859d1bae117c5e247e5916e1252363c50326f516fe1b581968b0b107c209843489bb14cc6528cb88013107c2098435083e1e643d384dd18fe00246918d130e3a16142df86a3a5961fca004c0091a3a1a8c20f44dd8012347420f84dd0d46348a26ec00109ba118420f87990f4e1c742c28bd90b7f138436387ee8013107c1f980e92646344412480cd18fe000426e87e51a8634ac2f1862100124abc27684e11a5a348408a85030d3a16fc24a4009a64634446a18d2b0c42033463f808d000200dc0048d188fcb033463f8001025a348c2cb8205041a033463f81e7038e347c393c5a115d11b1e2818d208d47165c2ce8a5f1a3d16f6089869f23b24efa2d8c245123a450c49545858e2234b226ec4dd0b0a135426b8dae8b0b12fc26e84b71bce13546cd44dd896e16142e285fb231e137468784cb19e9137620f8585096e17148c785fb09ba17e43f992af097e1a8a2c2c4b7083e161402391c520f64abc2d884d7097e1a8c6f385bc8d4717a46448dc91baa239c6f245bd9ba6323c4938dfc8b6312dc25f8cf509ae379c6874585896e166c2cc85850b624f6425745b18b623194265846118e516c614784bf19e9137626e8df30996377a26ec4dd098a37a22c2c4b70b0a379c26884d71be5161626884bf1bbd14de0f287770b0913f62cd859d0fc912e62fd907a883f107c67385bd083f16742cd91b9199216742cd91b9051234520a7c1152741051e15b832281d3180430184b901d221040a386c70fda107a0a3c14f0c02180c07488410e221e9c3cc871d09721a8c27e8053083e051c0c7828f0fe9051e54f84ef028d13f60a786010c0603a442087110f4e1e6438e84b90d4617fc09684fd0a6e051c2708a9e828f166455685971566051c5258a648a6f084c102819506ce10cc8c88d1a89fb053c300860301d2210438884b90b6216e4366891f1016205c20f8115119d053e3d3879901d21c7425c86a30c02180c2ff84fd0e4e053c096817f0a6e13ec3fa84331a360184592414f8c0618043d3879901d21c7425c84fd10821c44029841f0fda1b1c277814f028d1fb638885b10b72))))) (q (q (q (ReplayFast.packedGroup 6 0x4eb63cf87970eee2b0c36d91b097530e545d453ab86f20c3c6bf52598cce442492c49bd8dc6201a4dac92713691c863cb87a50e4126d64de89b90a3a26d2946c25125194bde01f84df2329477e35b92f68ee30c8c3b88326948f291c8ef4a6b8f3e1e5c5355211a0fa2cfa68bc55b17a52ea60d0885494e3345c5d48a70a3bf48448ef53a58a4a28fa9d1c22d044a256a86bc79f0f4a435a9d0c7c307bd29c65388a76a7371f0c3444c1b823a057a538c52314e12a8e3e18686953f306c28f8a9e9537130c5518a97952e2a6a9cbc7ad0f56498408092c521720ca25c6c3fb07f210da584c2a901720b02523d211044a087c5234ad196120e5c1cd8ad096132e341ca8b08903f1cb40d0881ea71f0eec15383051e514e1639581a30ac214ea40fc81f0eb54dc61868328a6c30a9c1d182bea4ab19b492a86db26154c261dd879f0f4a00ac98586db060e0ca408f86b8a4ab0eec3cf87970eee41f436d9170a273303489c92789be34bfc2c34b9383624952587d30917e92b56587839707362b52587cb0f072a2e4a69ec6071a7936c66d88df097771eb43d5862f05662eec04e8218a68714744f4532f849e0af2918c3fb07f210d24f8c15b03d927762b4923093b7276c4ee839913e124be4979278a64f15e43bc51d98db60ca2844c79f0f2e1b6c3bc87a521120c148ec86b8a64b010c0615127a24e2e8a4edc3970736276a98fc22504362772819d02f0e2240ca98bc6250ca14c561d1838ea6171894981c64f0bbd4a36946802a81eb03d42d252fd8f3e479c326907d23614be62108aaca5ef04a425952f38ade1dd2978d2f1057d45f61dc814d06552c7658e93d6a1770bf48be838ca0fb0eec5614b4788fa2e7a3dbc7b715212d0e0fe85890b59251e4a782eb128d2cfe3d6879f0f561e5c3d283bb057e1ddc12786db122e18bc85d4b1da7b62e7c1748b2e93d32c745a389e893d72cfc4f54b1d963a0bb41748bb2967f2d0c17a92f6963b2c7417a8b3e93d727ac5174b4794020bac5144b43976e0ba45a14b23a5e62c8c5de82e9168d2c8e83e8b22a5e74bcc51a52f785da2c7a4f5c9eb05d6280a979d07d140d36ae3d28dab122d2d0628f8b40a25314a48944ccb82f6332a978c09901854ba600c802701854b76212806ea5a7004c9db52d1946228e42b389e2a59b0ee40a281e49b2b1e7c3d28d94a58b03fc9469260a577192c34852af87760b1a954c5f70ca14a6e36d830106494a363d687ab024234da944c3b9058d4a1e15680a6a4f708fc93bc0d702112eee050920096df1efc1ed45cf87f6173a56dcadb16de0e645dd525d872e2b328f8d2f717f147663b6858309ca0ca2822c11f02bd34a63cf87970ae631163768778987746fc21f4b3d9a522cf461d8ab0967b14a42908c3494f7411453d8b3d23e230ee28e8aa494f741146228c3b14f541168228b3d23e2147453982eb14a52cf62948521167941166228a7b0a3e4762821c607086119fe822867f2085495692a85528b9f0ff42e7925981ae11ba92ac5510946162a91dc79f056a0e349005211845a08841138a3ca40318bc1594cb383fe32ca0bac0d302ea01ba53dca7b156d2dc627184b295bb2efc56e839916e129ee53d82eb14ad47c65588a7705d629528f3c3bb0db646928f0cdd9265d41e60ff9078a3bf29dc10d8adaa3b7093c16051d996820bac5da4b3da3b22cf25c5cb9f173a11dc5ca41d38442074a2eac1a303422e2a2e7c5cf0ba918b63168456988b31145dc82eb1689476661a82eb1761474e3d687ab2383025c04a8218a1db475410790ec952f147454b50f985ee43e28d4c1fd2589463e17e8cdf22fb081c1a4516b87fe0fe427a5169804a057a5d4c529175141460ff9050925f24bc9ae514d82c20d328a1c1a303f544a62908b3c9753149c5d451278ac22e6a885c3b122ad43f6355811f0651438618f812a995f0e941828caea1af1b6c35c4abf8f4a05e486b8abf07f645c412682510699435e334866d0f4a0ffc6e89171049a0d32868ca5d0869430e1b983eea1630dc41f74dc786ce371a84fc4a70d7142361d79156a1130c1495d508786920d1c0ba826aa0f3083c0855051841e0422818c49d0a213e0e0fe83ec8e431b8c3904f418a1a139c21d45d58baa19c2771c4210a19392e30384389c8b093412883469bf715a46fbcc230732068497c4dab884236aa48bc66b122d37ce182838c9be337642ef4ded8f5a1eac85c815e9bcf1e7c3d2849d0dba1ae26f1c04902bd377e0aa81989bb30ffc1fd850c9baf05e41a690c51ba309441ff86b70bbd373e0ff922c9b970d9c92d4dc986020d226e3c30124b536fe127824d195936ee25385829b6f0bdc35c4db1893a45aa6d5c49d0a1936a62ef849d21892bd657a8291267d369e11d85ae9b4b1b143ac4d9f81c608626cbc087020d35be2898d6f0a1936562a982070a29207e40f81ce9b270a241388e1c9b1f363c79f82711f05364692191e69b1f0a2413e8ee29b1b0a5413d82871dcd36262bb923e9b0f284429489d09b0b48440c14241848216ba6c1c2fd21a935fe0bc834c9af70ebc94b4d79a0da0a247a14d3f810e34fa6bbc37123e1218e1e386f910c621a26bac2fd065135c60fe854e9adf05cc2594d6d9e5a0a1c7224d6585fa358466f4d519aa20a541448e0e9ac3081c1a64d598aa2152c0d891809aa3) (ReplayFast.packedGroup 6 0x32ba68ac7371b1130a63858d32984b183c68a482b82e63092125c24b10552e366148b8d174130a61a8835f16b92e361ac8b508ee300fc67645cf9ed209cc783406d84ee3d72011c06d00461e7c3cb85cf07761ddc376808320fa46fa011c5cf0776008c16347218c0e177a011c79f0f2e173c1dd87770dda1dec036802300fa021c07f8101017e0afc8c1824f0ee21c84962495d952e2fd2431cfc11f6639ac77b85ed10c649ac8f5436386c625745d0436386be0d8c5374863880e2c0c01d8e608ce318f486984028b9f01b432780830ce21bb48df843510c619c436d83bb07f6181c98585cf265d218e03680830c9e19c437691bf0db60934304930b0e430fec21a45cf8ce21bb432683bb00da020c03e8087004603fc08080b9017e0ae48c191e50646173c94646718f2e483c3cf83bb0ef2008c19593c7064a0944326806d0e4218940438863086a0fec3038671261634f494d835714f62a7e7e18ef71f66134c9da4a9797de14a4544499b8e261c54808495d86ba2a2a011c06d004619948a88e130f3e1e9404383bb0c9a380c15f82c70dc62e3404c82071c75256e54f8c2892af255c4cd895c92af255c4ad8521137d255e294851d12ad130e2618a96852f09dc7b54023852e008c33785cf0cd619bc9084a6ba79e134c26a8eb0804701b403e8087052e29ac3cf87970f4a4c441dd907d00461ddc3718b8d06f205e482184351a260b1a8f3ceaf201e3ebc2de9012a1af20ec43c5053973e2df41ca8aea9d93363c7184eb7a71e45c24dac18904310a5e98889b500da021c3d289bd052e0de2338cdbf01aa19b41dd806d010601f49cb930905520af214bc7a5137a1db432783bb00da020c3cb920f010e189414b866f0cd6173c75b8435238a4f1c27083290ce209449854eb788424f9a14bc7a5137a1e5c907806d010e0a5c55fcaad27cd0a5e21982968ce30c0486b42978c0e0fec03e8797241e2afc33885db0602492c14b49b58c9e0eec03680830f2e483c043879f0ef21b6c37686e3237e0de421a864f0c4a0fec3038abf261610844da4abf8c0e297455f8670984f414c75b84d509763b2254eca9d184d3eae804900d1f5616f475551d185c62cba8c1c0451bd9454603093d8a1ef1e7c3d285152113081c2a74f87a2a24f6279bc1b326293bc683a8f4d04ee3e1a726c5f1007e137c8e886d09c9739dc13b8e669c8f38847e74e319e023ff413b8f649c433be413b8f5e9c270ec49514e03877646926c9c8af11fa16ca6c8c23f0339040e06a81029b1b0e545bd4d298c321bdc38b4b8d971a0de260cc60904d1245648a93a0953b306454e8aa58a2e2a9260cc525183134463e092090d11168e2d18e3099570bf47944c1b8c1232aa5c6c31306992c5e719828f1e112a8e0898b16922b24545514b5ba44e24549cd4b3f81264f7a561ce5f1d16071c782406d80da041a431c23d0762460a0c9cbd717aa11dc5e1406d80da0eec3268b8d25fa093c15f406d80da41f459f81928b4736346c98d10832701b43cf879707761dda036c06d0dda306a036c06d07761e7c3cb832b0ef205d69e3843e80db0ae405c80bd077618943cf879720f210fc1fc92cb0dda1de49e3832904a201b4656817511b64c2433880d325b901b61dd843f25961bb43cf87970ef24f1c19482510f4a01b483c84e10a2234a49dd920f096e0fe415c91a922f20d3c327862526221d1432982550c12364419c912b0bbe08dc134837924b21a64164870f0b46064c7078e4d1c06391c2d88e208b470a1c431819397160bc45f7858f0b462df45f48b5b03262f82431cf431e6e384c77841938e62218a036c79f00da199498883bb0c9a479c8d28ac3235241e437190f70f4a02e471d834b057e4f0c91d83570632064a71dc31324760afa70cc28b1c3138ae11b8194967f1bb436d8b8d167d30ee08a84c914c52cfe1dd82bf0c5e093c05e91bf1c96177a011c60907760afc16b8023167d01b69ea806d017a1bb461d406d8f4a01b440381749c3f4ed47144c1ba59610fa44fc32b18360c920bac79f0f2e0eec3bb82b9195a173c3bc80b9017a4c4421f93c706560ca4128817506f208dc926417584a20c0417f930b24c2181c0ba406d8f3e1e5c1dd877705721de405f80b9017a4c443a287ad0f561e941268609087e0fe496593c726164c2425b920f09c215cc19583290d32422400f80d300d201b428693bb03720ce410c8269046e0b2433783790e1e227c77f8eed1e16384e49586cb11e2210a44fce130066387c2f98eb122fe3fb4803817f113d387e86e882d1066429c47886cd1fee24ac7ca4e1d86560ce41944e139c6a387c71585b11c0138163bb8d130ef5379e2f990129b7717a483b42978f3e1e94337917120861ae46f38dba84ff09fc14b8e131c0a0a047044297852e0a341398e1c852f4f5c71d427fa7ca0a5c13f828b1dcd4f969f28ed905063c6a9f2c28f04ea3dca9f1c5ed0bce3d3a9edc5e90bde17d482c4d91821603546c853d98c1209aa64ac04119294f5e13b8e1aa2bf457c2f985f51fc54f56327907ca79f3f8c26b8ea4a78b012427290449c6347dc71893c51c0d47de9e791f71da94f3e14782751ed14f36718828d1c0d4f1614782771c31226634e86ce8897226422553c39eba389413a8ef6a7730c7c0ca53b782520ca287bc7ad0f3e1eac3d2802321ed)) (q (ReplayFast.packedGroup 6 0xfe400688ad008e46fc21984b7116222ec44a84e108931124463c7df116e4ea42488db4912b22546dc48bb801a16542c885930b1e155427c88bb134a2f1c5ee8be71b56500c2d448bb8b2a164c2c784a10936268c5ef8bc50b52245ca0148b1801a011c8df84b7086622b48f784e913ea32fc63788bb092236d444ad3a9112a15aa076c0f10932003445685950b1e30bc8f784c1096e13a44fa8cbf18de22ec2488c6301da15ac24088b1118d31be31386290a9527d64fa8ddc985f03c424c843d115a30bc63784b7088e15ac633c4b7118622dc2488c6709c20a3c67c4c67851e33ca223c4b718ce15ac27088c3088e318a637c0f1093210f461780a9115a1e2c2ca859103e6164c2c78c6f17be2f445e28bdd1b2244d46288a0f173215c42b780ef15ca2f941cd927498df16542c8858f08422f245e18bc718a215bc5e786c50b8e2f32628c4d7196930be1fc800d115a16542c985550a56133c5e89367178514ae2ca85910b26163c27c852b13462f7c5e28bdd0b4e108c25092e7181318a42ef452b8b2a164421084d989362f1a24cc4d91bde03c445685930b1e1c44267849889b303c400688ad0b26163c8f78cc10e22135c24cc52b11861f7c9d4849881e303c426c49f5892222e4462856a81e322b42f280f089b3136467149318b2a16442c9858f185e108460448d9816e08c4084489b8f96169a01ac8af1135003601a85f90d2200322e3c7d127ad003600688ad0e2200d42e3867d0b2a164c5f08bcb17ea02c49e745c78bf2341c1448d628ad7164c2c78c968933341c6e08433051e31ba224c5930b1e230c64b441b851e3142006c035115a1124645800d1bd617e46808df50e9a16442c791eb106a2364267856a801b17e468085c71bea47ac68080390bf237d42f085950b1e20b441a883119421f7c45b88b311fe373424080ed18d617e46fa85e10b2a16442c9840d086636f420c841b0b6e16e4006864309321d149c68de0889300d42fc84490b8f37d42c8858f1abe1a443408be917de12162b88a4a889300d40258d010bf237d42e485c7115a357c34886811262030c6af85950b1e1a040728485116a20dc6268cbb1262164c2248be117961d3469f9093084237ac701850e926316542c9809b012a2f849198bca806b00d46718da309b30a246a544498b2a163c3408d9308fd111e45b8490806b22b401a85e101e3164c2c784d30e22100c9cc852a806b22b46fc85e118d600d46f584d91b5a03c46af40358bc200d46e18de10b8a164c2c78447232e32ec26f8409111223244fa44478b2a164429f8dcd1262220c4478447089237d4047809319160ae469d4df99bf222b28ffc0630869465e27291969bf337e46808b0311061f7c44688370b2a164c6268cbb23fe013c031841b1b7947fe0228b03111223242c9858f09a614b40bd80889b87131c6e14df989a603942f08dac9b8710248ff84918b22164c34e84909b5b16542c784810d4e100a4acc10112b135a604d802a9a1b026401544938b26163c0bf84bf0a5a124c45b88c2912b232444a4c71812a026c85644478b2a164430f844693eb05fc29648ad9bf222b4638828f1a1922b66fc8d69115a1f7c4fa8dad275210cc6e153a98b2a164c9d44d699ad237e2249c5910b2604542494d698b2a163c23f86851ad1507608f802a997f16542c885930b1e2f9c5e38bdd0b5210840ff850e91af1f542d348bb8b2a16442c788b9117622bc46b847f197e15aa4facd691a1a16542c78b0313ea221445782f3090127d62ca858f13e9506e3e683e8889b187c22654198ace0e6c62054178f821692a0ac3cf0e021ebaa07c25505bd498e323926296c702945b15357a6ae16a2a06c23b0b51500e1008472a7ff1c1c28953798be64de206ec0dd04d928b63208a2d08ad1ace35986af0f5d4fce38187af0d661452516c0d9216527d658186a708fd22fe10d821d13a11a9e4588886892b1aa435387ae822f1a7c08b82f9117e125237ec14502ae46ea169ca2d072e27d2067c0cf05a51bee37e86fb0bbd4c0e3249302a3e71f4c1b991f28d13195423d8688a73708a49cd436f82da08ec380919d06de065c18c934ca7cb1c2c9508c2506ce30a29f1c23f0fb244429efc36f248d4f662bc85a6a7af1bfc38e53cf8dfe4f16210917b041e11ca9e1c22900ee0bbc9cdd33501f54e5e17a93a0a71f1f5434a5367884210f2399c7370e661e7440386e10dbe35bc2138734a6671b8440347758f8e1dd261fc421260d212630c87bb018e44344248c3ea63f009c22c530b8dfe144a984c7d10b4d4bf680684cd1fc501b603685cf8b9e0a341408ed4a5bb182c3d752cda6c600ac8dd806105bd3dce13882851ee54b1612682e0a51b08a45ad526b84520f7292cd33501f149368608132a49711ec9b3406d9f7e01b477b523b8402082405f8c9f259a055c9a552278afe1df2161c0a9058548463c9879d0e3948268268fc8a3070eec3be46938f3e1e4c349507d842e01e209ec23b026f1f443224005827a001409b5031838e072c7514f6b8bf21942390c3fb0e412c3605293bd266600aa56dc39716192b465688ada9e6f0b5c8a84e618062507271dc2ad1e6d306e3178c1a9c2717d49f14e0383be4f126e4c223263d371e38190309b131c146e445ab847616aa351cd130d4534f63e8920e9a671c146e34caf8e7a) (q (ReplayFast.packedGroup 6 0x22521ffc43703dd0ff611f85a887f31d649368b6e87bb49b41ee41ef801a27a40f786ab07f210844d741ef93d200340f785fb25650fe62a28469132627a20f7c9e90a8a0ff424881ef0b1a163c21689b909360fe21fec3ff07fa0fec35b442d922e10b4633856b0bbe113c85682150e061eba2a2c46913d212440f7800d0b22163c4ee8c1e88d312444e089e908d21084461446993d212440f7858f154e082423485450f3a29642a74aa793d212440f7858f084211cc87b8a5989362f524fac56b0bbe113c2a849e9918e12462d389e9092215b45ee449193d207bc24849e98c8a07fc100922e93bb138c1fc49938a7e0fe2456c527155107be4c9921503de22b42c989bf8a4e2a0a354c6a90d5629624c9c8ad118d124e0db87410719106e1bb823907d507be45688c7115a003435d878b0b2207dc0f987850b26485489a85a7248226fc5ee9215115a164c2b78493150622b4006878b03ee07cc3c2859315ca1aec20d839307360e644c9899116da1b9c36b8d05122e0abc37d81ee937f30cc5538bb5160215bc61e89a38736106a4cfc6ff22f522b625b800d084222b445dc43526ea10f2456c5fb086922561ef873b84161c5a381c79d0a12318a2a2c215041e16343d784210a2a151423645478b92176c378441b8ad24b7c4ee43f9884230ba076c3fd0bee3022006c8ad001a27d41fc80ed0e761914100841b0e06151c919470388360fe439d8645040608040ff89f50b4e15b4076800d0b1a267c4ce842d0e061e9448b84a70a211c0e2b587af215a1c0c22785de88370fe44fa873b0b4e15b42ca8bc307f21cec4fa85a70ade03b4456859527ae106a39dc9f507f203b43ca873f0e7616545e183f90e761f2c3e888ad0b2a106a39fc56d25fe07fc2d4473b81da10de3cb8795278910b62e685d1085a319a076c3f90b2610dc07687d117c503b62ca8593178a0fe44fa85a70ada164c5e883f90c8a08ec10089f50b4e4904907913501da003445685930e761cfc64190b5215a198c4f481f703e6164c5cc8ae515060e6c60a92ad13b91cfe8f78c968e770fe44fa85a70ade124e2c98be4886f0fe44fa800d115a16542c9843709261b1439d85a70c8a15bc1008c070a8e42b239dc8ad09261b141fc85930f962f922a3cc511905124e2ca8593178a10dc1fc89f5001a164c248856d22d6169c2d492e703fa0804227910708e6268c92244918b262f4221bc70f07f227d445685930f2e169c2b7856d0e750fe62c9858f18de124463788ad13ea0fe421b8c83194110de1fc8c6f13ea00342c9858f086e124c1fd8421084a108c4df8c170ad613d427d8c630aaa15cc2ba812d18722bfc2a3845102ba4c622a3c5930b1e26fc0f9873f215a2e243d289171b6e37da249c43718de163c2c988ba886f0fe463789f5001a16342c9858f07fe225421b8493137e305c25184a1122e11b423984510a8e14fc1008215259213fa44acc6f0b26163c248c42117bd0fe663789f5001a164c2c783f91916124444a8421084a26fc60b84a30942103c015891708a2036c856489587f2164c2c78493137e305c25184a1081e138448b88c308e6114444a4493894e126c4dc8c66892331bc00680ed13ea322c4568491092522ee6178bde89270fe42c9858f087a31ac6f08493084210942118cbb137e305c2b584ef009a22ec2a78451036112462ca859308664c1c6de8de1092222e4448841921de17fc9218d26991722b400680ed1916325a650c46d08de1e94107917b118d325e26b8cba991712dc6434c51896e46fc02684cf18a214fc26b84bd1961321e02691be836306c40154c8389a6133c25e8d9d0a7e366263dc375033131be2c785951791319e48b846d08e6113c10793ff0bbd318e10484670aa530be287850d041e1e94239419d846206721edd26f07b52f1e2ca8bc698174ab41ed4c05a63e177a4fac9f517bb16442c98bdc98031f2c9ec49f58b2a27044fa8421178f16445e349f58b2a16444fa86450f2a1e5c600851293eb16542c881ff0402144c3d289f49803083c4fac473178d27062c7859117cd26be236846f0f4a083c28a48c78b26163c5ef48c388da11bc3cf92d89177152c2a6879f25c922c665091ea8e7f06dc932473b97c62f943628bd08d6f3654236456b8e761cfc2ef452b81ae11ca26cc0a308b1126606b917688930064014815e888f00548b4441b979e1b145e6409b8096026c06140f18c3616e436640ed915a03b433e85e50b2a163c388847f115e22cc47e88f90c3616dc31f40ed801a03c424c80ed088e46fc9658047083631ea223c8ad096e13642aa84e1089215ac2198c67088d136645684b70a560034219804707f216542c887110ad6230c46287df118e24649d484e9190632a49df8d7304a204a435b88b109b224c2458c91708da11cc04d889581be00aa295c4b707f2003445687110ad6230c45b84910a5613e464388c7009a22ec63788b1084a108421188950bbe1cec883854b0236028c01548b19262444c2a5854d0f3a081c288452b915a12dc2b588c30fbe4ea438883f9001a13a4458852b190522c61fc804b087a22c445d84a30942126c4988425122e31c401549318b2a164c2c78c052612300245dc5950b224eec49885a70f2e1f449ab8c0a916316542c888950842126c4d748958b26163c4df9309138103b6078849901da) (ReplayFast.packedGroup 6 0x349e21393e68e7f0a247b9401b80c61cfc34892c30b5e1f540ff86950f4a18943308cf30c9614440448dd1008a4d6c00d473f95ee349c39f4d379e2e03f4746473f95ee35241ea873f0b3e018c69b80e516063c6c2f38403110a22bc2438f1496072c0c1448885205e22bc2434d3780860222491d3b51e291dc678d87111e3d1cfe693913517ae4c346008aeb15122e7c5fb821b0a421efc5f087710aaa15842d38be90f2a1cfa3b8cc0117ee44d45cf893710ee241c43e8873103a0e6c69b856d17d2068c97d89230ee2073a69bc5a91cfa40b411f93e09a4f149c54443d5850a0f52690c6ab01d9290e05d844689870b1c238c099057d0f5638a84710e260f5418c8f5087ab3a5c23887131a922bdc387818109aa34841958f2509861ab41ea8f4b14862a049fc93510d222eaa690c3171ea111c62388f0c898713540e48d27110111c66a4847109863a5c01f811309aa06049d844c38e263d441908f2488e30e4c1928d5b1a923484307824d008a01e403183fb184a34dc84582d721aa4fbc2388f47014a12ec0159337029205043ca84c3241e02226afc7950f4a1a526adc393064535262198d491e5a10cc6a482852041352e32682be9a9310cc38a82891e2534fe6c485de95ef186457b902f1a770a1479f4af788661a1457b8f1b2766408257bc4330d0a2bdc1428f2c95ef1c4c34286730e1e34ec69f82851ea235247a585a11a962bdc89a940d06c52bde3898f510bee1944313862b0b421c3c5f98d5f1e4a356c3ed935107ce45d44d081fd047a2ba4210931507322bda6afc3b905760c845748e63038e3a5a6adcf2507d20f545ce4d4b8ece1bb42d38bd49a930a143b694051487138c2788f471d2e00fc521814e9a7f12dc25d84d5099a34fc1428f509a7f50143b6876f1d965014a0d87670eda169c824906f07aa4fbc2108b8a9a771a049a04d37984a422c90190d52371349e8ae80049a0f0d9411c8c5f26a134063eb91e899f71c448004cf98b5e1f540ff81f70d2a371c679c6632085338e3e886ff0e49330606a82de997f1bfc2884cbb919607d429d4cb587fe4f5a658c16d1a3932a68ee800499431c2c6bf4c9d8a7e477a64bd38322dd322e210852a96cf0aac8874993932646e222ac45916ce2d8c90184548157032410f83c30b2a4e5c522887d228602aa641c1bd01e5118e38093de815721ec487887d1152200417a87c304521a2432a80c90bc6118c07c861f0156190c84c844c98df489407b4a0983420e640e8441b8fa6106a474c2f105e6282217cc1e91a26079212ec10d048e1a7c08988e90fba097417c4c6b8b364a62633c6b10619318e2e2865098a70bd423d8b5a98a34f5475b4c3989fe2acc27d4c338d3a04549c44c2f89da07c62fd91be81fb0114a0e40f781ee07c407e4c1f89a2133c7584c1d87764c5a60bca870eab362c53f46c3998e314c13d8cd08423080c10881948c771b0c31d875490ab1ee40d1856110a93026064924a980f08a417a8c038192481c4204bfb8e0a0c041a64be5875a0fa25eec37307d12f3e3eb83e8978f1cf46f94bb5876a506a5d2c23d25e92e2660c869481f70bcc12b80c70cae24ec93480fa96df09cc13a8e2496db38647ae4b018dc61c8a57fc36d156f1c0439248b18bde22c24c7c98f131a00aa553c619053507ae1dc81ea9543131c9da46c185c61b02547ca8f16320b9c5cf4a8f85e247422a3c547064913ae8ef84eb064929e64d791da94b337642888219023e4d2a4f4c0630352142c10c49dda37e10cc2e28d6e93830d7c53c49bf956e0d745de48b1807222c2456c9bf0a3222b24dfcc1d0a422a824dcc9b9137e2f8c28d8a8a937f14644df49b995022f442908bd8935f175c2e486509347093c9624993a18a422a498c3cf02e234dc47cc7010691231e0d481e49187095c5a848959a92331c13e8da08f17089411489d48f0b0d9c92346c186a2095c7ae46bf8c42190a35ed0311caa0724736467195c62f6c2b38bd48c7b16ec2dc863d0c361af435f86708c7b16ec47c88f5111623fc20186c10c791b5636a8cfa8eaf092404687dc8e07327409c444b88962c0a36ac0790512356a2a4c5f92725150e02580c289ef15242a184f68b2706b411a857103d110b637f850c87ff1b9436a85de87f30f4433687ae83d708c405f81ea83ef46c434a41f3a47645da0f7c31721a9003600681ef178d00361ff913503de003435d878b0b2a07dc0f987850f1e164c1fc81fd04762254381842d09361d5a44ac3ff03de003435d878b0b2a07dc0f987850ada1d5a1fcc593001a0ffc3c7913503de1aec3c5859503e61e142d481370aaa2e545e783f91799164e0f7859507fe1214570442d87fe1e3c89a81ef001a1aec3c5859503ee07cc3c28593174a301c547839b13462fec2b685a712621f541b0842d18051e3e3e5856f0b4d1d5e5ca8bcf14fe268c5e147038a9e1e4c2d341b1836a06c235bc0431ad1163637f87d30e491516117819487ff31bc0f7c1ef086e0ffa234c7cf0f921bc21ffc8c708d207bc3ec87cb0faa003435d878b03e61e142c983ff0a8a2f845cc8be50b1a15542b88ae507f30e6c1af83f88b1b003435d878b03e61e142c9940d14962a0c5728361073610b6216875716dd15161ff81ef0fa2164c5f14491847a0f9a234c3ff17b910b600686bb0f1e07cc3c2867d0d02)))) (q (q (ReplayFast.packedGroup 6 0x1a444dd89e785be2a3a4ddc06308621c8c845899321aa1b9c6e848538dae1b9c2ef46dfa7b6384c79785e31e591b4e36986df0bbd015e5eb8057151120fe1d682c68d0b20fc3428d02907f413c3409058816b02d400143e58282065a05ad08b016a04d63e98afe816b422c89a8691016a1e543859111047220fc59e40b597ca018c84580b5026a00546838088826b02d409a804326520f94163483f99720a1468f413580c6183c89d908b184a09341fd80890056424411c912f032d02d61e583fb010608f405a87950f2e1e64001824d184a422c06a91ed24462a4c69c81348ff31fe417982f1140d1fe651a82ef177919fe10081968a7f14fc511463da5da19022d9c853216914fe1778baa8a630bbc5cf44f1a09a19fa243d01f097a408a1f8cebb099e3ae213cc1af0719096630586ff086104d6127806307f6010c68640578a4a2fba008c43300c60fec79684bb09aa134c7a38e971ea203f41278321057d000e219806307f6000c3488d8f176e384c3fc86810a6216cc138853f0806221c47f84f1007e004402b804301064f8473140578ff2384c67690db16ce3bcc12780a5005500462198bb709e200fc6c780030ff2384c29885b304e214fc201888d101a1a44087801102f6021c09a81bb0d02284c07794271cc50046012810f002e10cc5db84f1007e363c00187f91c2614c42d9827104f2358c29f8403110a22bc44682470d020fc4006869100c6022407284870906167c2d0845d1e96015c54e8d0b02e632fc09484a9194230845af825704b22cdc00880d5088a0b7c5108b6680af043c5db803f025a384c201888911e2220c45b810d111a33f4531851f0c7a122409484e3093e128c7868f5100ae30c231ecf4709f64dec1898f0c89e310cc5db8d8f00061fe470985310b6609c413c8d630a7e100c44388ff110a22bc44188b719fe01e4340869100c60fec74b8045031e022407284870b3e16847a5863d1e8e13c408e8f0d26f614040a48a9c89e33a5c41f84f11ea2436418d8f24907f26ec0af802b2696236231ec04507f6047c272904513762a74118934b13d116ce2988ee708664ecc5db45319b1e000c3fc868108662edc709829304fa0a246b1863d1dd614c4189831d007e13544408ed71db6220c44688870226043440688ff0b6518f634084d30e2218f23fcc7f904fa0a2477447f99e9e09c47c445b3827618fc2d983990b760bea31ec4030c7a473a001c43300062edc29fc4d509a614c6298853f05260a246b18e89063e3baa29fc5311dce3a7c7c5831f0e7d14c613c827d04e2358c74b831f1ea1119e1b88d72865f1f3c0fb42a185420b9417189fe85432c6c17789e681e314fc27d40afa63a162a004cb930b0d000e00182bb0012352413e8d8f04f2358c00182b91de60b2c0218433176e02bc8f29203031e4fec74b8b67110220fc19740af9e4a018c4b78b29015e2cb40788b2f151e0bcc23b89e5164e021c8a484210fa64f9a078c0430c9a2ccc0788b19252a4a8c64240f1974e0e6c05f8ac0815f0fec89a8a8f0c9633e2001c00904fa35242198bb71b1e398c01d84051106223445b87f900063c9469f82b71de5000e077803b00c60fec0578d3f0006022c0478ef3039607145b3824f0c563d2c74b8ab3008a2d8c7a3802b0a6204741508f0c801335242198bb71b1e3b9c2f386850806220c4468889110a429c3fc88f10fc622bc6b480091dd61c4407840099db63b9c6c7868508662edc0048ed30572397401d80ef015e120c047845d0c822d9a004cee70526358c0048cc708662edc6c7806307f60a7469f8e5d008635fc07282e5011224ac0c8818916ce4fec23393bb240608644b781b09aff3b9c1498d630d0a120c22e93fb16ce45941be83131dad35a66a48d691dce0a4c18e8d629ad335246b44d3f807634fa6b4c433176e3b9c2f38eeb080622244788711110a1f8c6c7868501e1352621993b5176d34fe07793e8976f2edc76e827d1e592ede14482711eed2d9e5b3828904e23df25b3cf3904fa3b8257bc5f127e1248e2e98b668ee309f473143d587f6109c6d4401b80c62bdc6a483d50036021c04287710d22192c3238923184a358a5d3c2ef05c62792590cb9d0a462e5a517cb9d13db14745cc492387f6199463f814102d2065c69f820105bd1dc66b98b2113da248c1778ba70f4a1e5c33486070cde410c3b88523242a28ba3b8c94f276a288c6d886ef0ee12e9e1fd8c7f028205a48cf8197145e080428e82df1ad228a2491cd7307f628144918c7f028205a48cf8197176e080428e82df1ad22eca491c7970cde2e9c4919215176d248e291847912452c8617282e3140927b64f682ef164135ce1d693509ad3422c581c2ff21a90ebe0a68808828f0ebc8ba401b828e006c57b8a9689570fec21381730a2212ac2ef41479606051c1ea80631ac60fec1268c25211619948f48a93268d2c0e0a3801b07aa352457b806301122bf482880e50d221c3c1fd8d63049a183c612908b0cca488c8f480d51b1218ac3ca87930f9204242ef9337046217dc05293e70ee2497c1448b030b0e40bc2d090369ab728442918a0c9a7f0fec126860f1a7e422a0a3c70f0d22006c1ea8019008a191c95d8d5b0d220fec6b1860f184a264c84585df24060c040a34d638e7e3b6413e8f1a9ab7356c1938d271ba1356e1fd86ab0bbe) (ReplayFast.packedGroup 6 0x214e974932e8a7f14fc17988529b171f0c90b4d89845631ce23e8c729b071f3c38e4be58fa62f925b6cb6f16d935fe3cf877891830f0c0d188c09aef1c041a54d738f3a1de228ac7a50a291f9e0118cc0882b105424787e68b571f2c2d543a5874a4baa6b4c3991e55314e32a8c52890f121c26984bb2069358e11781e5040e065a202c52f273210126adc7b9273535263e182eb0d1534fe11d92b69a7317a44224d3782aa0dc419140fb80ee03ea691c37122b134869d7926a839f087c0d181ce9a3f1cac3dc875898471c049a6486790ce308a686d0b70d990d1e3808346848b091401c808f251d342e12285ef0c3e4b8c86e4d078fa64522681c47d250533fe011922299fb1e743bb406d8a1601b267cc6ed0ef9200e3dd80c908f619541798619100533b61a0826c997b42548a54cb18f9a0e847c19186990b0a9c15e4c3187324d72614c16f0a1d3086070907e97bb08bc0a681e8977f0bf447c4bab8b8217348db4ba7834e05140f44b91a1164bb25b3ca0d05de2e5a5afca1105de2e7259bc56915d12c3693c8867126d2bfe1b48d8295bb1dac3b287ae95b737c42c54ad38bee1a12559c6e70e452a76792827d1db528d65d38b1905ca27f2511c7d71aed25660f281ab2815237e17e834c8ee30dac61441b383664a1a39fc5670442237a312c7d10e49142e39f8d231ac5004600882710ee1004673482891cb9000e008800288d31f4c1d68bdc87f7189431387ae868747046cf40ed8b82502206cc42700371c2c6eb401181b2422c126806307f60044042836700360d0c99b4011a1163094076860f00220fec8d68469075a0d941268e1d07ce0c8c2fb820106021a12234d08b144643142858959184a199434a87d50f9e19cc307824d00220fec2348dc724c5288e4ac8c250cca1a543ea87cf0ce603b48d6860f2116093400883fb2372480c15b92631c3a1b7423449ff8db650124acc0ed1101236651b82ef177d220644082f305e227f2440ca35173d006e06c908b01da093403183fb010a0d9c46c919d00364cdc6af87f881b3018c307908b184a03b4126801107f6005406c80891a660d9c342801b0bee1c8c44088d986ce341c11c8795222122061268d3324c61fe2429c2f113fd1a168b885df0c5642ca298c3b903d911a60768d0b184a340453882ef08ab356c50a411f8bee1aac23440ed80c6183c126801107f6021c0418c2501aa047c8f68afd20a2042411f80ed005631fc15487a50f2e199433780a7132646e4690871d08aa4bfc698430986360af2076cc25023e414457e824d0c1e422c0088057086600942988993216a03b41848149187103b607687050d5a43841a443098a62422c0088c2501aa047c084823f23da0fec126860f010e0c24440868510a6422a440d0c5167a214e1b48722861347a493187950f260c2435c468585e229c2298c011184a1a1485a8063004a09341fd80fd0c1e34842989223056e4eda342c12900c6009412683fb01fa0044612853124460adc845805723721c2c25585f7065114c661280d5023e042411f91ed049a004402b80870f4a1e5c332866f132646e424f84ab0bee1c7422aca7105e2342a08fd08b184a093403183fb24c205c422a40b7835208c410c8109016e424208cc701269d02d63e3872480af189431592228023018c1fd88531102015c0418a231102015c06a80870022214c21980630bba04649768cad05be410c15587a5016a12ac1bc86e70bf90466008860f23220da4031913b00ae32f489588810bba046406a83d110a61a4421983fb08aa2bf4084811f05820b1c095823f05560c741dd85fd0fb61acc2ef445580c6183c89d802501aa0f4408087f5024611540afd0b51325047e16b82c08233015c041888110a6018c1fd8a230292220402b80d50106021c1e8801110a6018c1fd815f023e046408d814506360b1c08089591bda264c16f415f805623640af405780ae10cc34240578022015c0c784f780c646aa1f1c31b058d0f8656e83e115a60e6c5c843e1872a2b6a02bc88100221a4421980630006183c65e919122760d04298836b0112005400b8043226a0f441cf82c705820ecc1f083e305aa3cdc3d78219037213dc02b45318d22284c34885308d4f0d9c044462da5da18b43534a3585de284a158c2b10cd2488a31bc14507720ca205acca102524312008c011084218dc05a88530d22018c1fd8003184a264c84590d50252006c3fc808314472c240154881984a000a008c01100051a9e32082da802346e400890b5184900468dc8c252406029422e863710a610cc36f869100c60fec0088d1f14462cf42cf86a71e263c5423f88af110a100c44084bb1a6d1a9e68f8289204240bc81c804108fe1a9c8a34a238c6e02d43488a22802318dc05a869105260a140088a23810e006c3fc401199723cfc2198f2d0dbe1a4459e859f08fe22bc4428011080528863e8924093d3149461a468599724ecc34246378006214c61289e900860b0416a863693d3000c612806313d2022406a88530c6d27a60018ce721163094307885300c60fec0428cb1233a31fc08e8197040218da429c24d000518de31b80030c1e214a4f3c173197d26ee9de83a31619214e673872307f63094859863510a518de8b68ce7016a27a44dd863713ce0aac61249e78d22279a4f4c60f000526ee67390ad016a)) (q (ReplayFast.packedGroup 6 0x92a3d1c79f0d291e2e1af8da08de7195c6a446c387564a2a2ecc47b180d106e1cd885487b309c45b742cd8bb60b321c4c369177d0e0e4db86c2870300e44884335845a1e2a199c229272d0cc61d38caa801b00346aa42eba4620b242be91ba85d30e6440f40f5845603d2167c3c706690b3638285d88597480c69541ab863a067e20d86f307b2067c1db81ab0afa0b2c17482ed132d0b2e4a3857c8357093c15f8639057a25241ec819f035608ac1148332835709341758f5f049e3e340d58d4501520f640cf82cb059a1f043e18332859b0f640cf89970f8a1ef2165c57d059a0b2c1c182cf07020bac1ec819f07920cc43d1899712f60e243ded22113891e8e1ec819f0afa31cc91089a885d70bac379cdc307b11a9e06b90ac85d7067c6e082ea872301dc07942eb87b2067c1db82ea86fb1f046c44333a4422652175c57d05922c741be82eb033e09441278f290afa00841268019072225f4199825700da168c353897287230f640cf922104a2093c79486f312ae0e42379c251049e067c794857d0de6260c4a280c721351bce2be825706650e462be824d12f225c44a18333018e11f414091f71b590df61ec819f244209441278f290afa2614199825712ae25ea175c3d9033e4884128824f1e5215f41c882eb130a265c4a782e904a2093c7d6837d1f250e461ec8251049e067c794857d059205341918b1d06ce3eb47c9837d0de50bae1ec819f244215f43d182eb07211e8e4ca89530a5226444cc858f8dfe26f21c8c3d9033e48841c88251049e3ca47d68f9306fa255c4be897112a20d4c2be824f0b1d1bce2be8983128a261485489708b1f195c3d1891487b3214c0cf92b907b10b8e2be82e305ce265a2a3c7cb25210f666de898d07b2259c1ca82ca87b3255c4ba82cb07b2214c072898d1b6e25221ecc3d91b7215f4175841b13550f661ec85470f7a06ac2be82cd059e163c0cf83c9049e0e041988d4b0de51ef6116822b0442258c6db89408de71f143de87c1132e268c4e5454792ae0f64128824f033e3ca42be83c9049a260c4b68979034206ac42982bf1b6e106c31c8995138a24d410f87c30cae0bac0068f5f059a0cc220dcdc1033d0e262c7857d0792094412687c5243e21f443a81fb071223b21ecc19f07b2453c42943d98596067c12782bf0c9a26341ec839512cd0f662be824f1f1a0bac4d542cb84a2093c0cf8f2912fd06ae2be8251049a093c7cb8fa305963dba0cfc19f03550cce128824d049e3d541be8f5a833f067c2be82e3066609347234391a7462654113895287131bcc8a64333935a0e5c4bf41ab866626320cfc9ad04a2093c1c481ab08360dec199857d049a067c1ec8257108a258c171932f07221b0476a8f551eb6459431180931252210c8538e9d10ae20b418f893d1ed90e46918857d05c60e4412b85db0b92175c12685d112be30141c8837b0bb60944014824d049e3dfc7708f591ee21d4c3a785ef0c423dec7c0854716e23de24afd3bb1ec524f6850891090a3214446a48458666067c1cd898c8a8f1a9484b884487b325cc1cd895e833f0ccc2be83d904ae067a1ecc251049e0e240d5838b0e52106c1c8857d12e625dc4af82e3043e158442a82c324e9067e199837b07220944127838b071206ac1268f5703fa067c3c9857d0a8e258c4b582e30f720d441ec887d10ea21cc89180cf134a24f491b49a58aaa15642d6896c8a8f093c128838b0e520ccc2be8547134a26344d9c2e3043e49d24d2c3910ac226922a3c24f0f450cce6db833288370944126824f07160e243ce8d608667106c19942c38c720b0a20dc0210032022420d854684eb09d471349a3a3e6268a4d8c6190d15151e1288371160a34dc2a349a384a20dcc20d8323064a1ba422449578bb609442e485d7049a174465089a306ce0da44ab49a384a2093465085db0b92175c2e891af068e255a4b7c16f26150cce12685a286630e0c198833323c515f64b7824d049e45042be494b877a2f722bec96f134636fc2be89b11296253c23c89b293630934764457d92de36fc2be824d138a252c7644991932a254c28f8990929b03249cd494b8afa25bc4d189b1129625324d8c57d12de268c23e847b1361252e23b894a9b8f08b423b8d1082fb05f438e4d8b86be18646c54c538452314a53cc35d2785268e070866f134515f6127824d12de0b649b182010f2e45046df857d25d216b46e3857914f1371e4b78dbf049a093c8a093630f2e0b64100857d0b5a4ba46e3856f14f1371e4b78dbf049a093c8a093630f2e0b64100857d0b5a4ba42c491db049e1dcc15e457d8f2e48342be89af14f2093c9f54dc3817e4cba6e0c24f1a9536f61278db725d20af26dcc24d1ebd36de1279311254626bc15f4d85844601dc0c14d69843636146b44391836e0e426dac251049e0e9c7944db1847e2dfa4eec7bf2735020602389dc80f748c411b8db100f6020493092bc9b6348c408391d501a649826d0c2f10c3236826d6c7c505de4e6a3afc2350af6079a3aec75f0f021d72628d23118a107ce91881f29b532c3c5f84cf78d3e33dc3664da38dc21e744034da1845a11dc32a8d8a9b3f12fc7814d9d8bea179c7834d99983e3aaa6cacc4d007a49326c9cff920023aa44998f009b231ee48b083d88d7b1af473a4d8f9cfe41040e38eb28723094412787410721) (q (ReplayFast.packedGroup 6 0xbc66684011a11085e0058d43088200bc102803f00f24b8444388ff0bce41f410b8dfd0a66100633e90da842f01e483e82170e22002c6a1802f040a00fc03c92e1110a1f8c2f380e90c364bdc33e869f12c1002e200800b00f2155c102803f00f24b8444488f120fa343c2ae8cc2801700bc102803f00f24b8444187df01d20a2413b841f20fa117c20e800b089616ec102803f00f24b8444488f1198635aa200cceb0c0a01e210bc205098e179c62b888d11122034478820509be00fc0968401092e1b542cb85990912432444c84fb1179084e01d9194841b4ed4102402f840a00bc9da8cee805f081420084970daa1c9c25d802f1ba9081610284970daa1e642cd87a70426085c2198047041a471427080790e3a102c6ed85811b65114e5e68a1508f22fc2205c79904261e9c10b84970daa0814106871d00f2011c8e284e10b2e166c2ab840b083e140c9c8808727cd083610b82050866084c3cc859b0f4e01e438e84531bb636cc10685819baa1c442818be2841b085c10984970daa165c2cc884709c21a8c2c08583077a0832229c79904261e9c38e87ab0d1a01e42cb859d08a619f46fe87111b51114e10b82050f32084c3d3871d0f561a3403c84330b2e166c2ce8b3d17ea1c446e285851ba603342298a190a0637a23d0d38109e511868f580392701085e03c8d4d05123392109c46100f241f413b8ce4840b085c4da84970daa084c2cb859b040a166449387a1032926d610b89b50b2e166c9f349b5842608149e441178a06045a141c17f15ed085e3cc87a700f21c741418216935b125c36a8cf5108e324a393c4970daa1c9c4d68daf198a12ec4238de8935b1c9c24b86d509a612f465388471b351e860a685828a6f0d7c56a420d892e1b543d087990b2e081410685990a6d118624b84610da922de4ea89d30a3a275a27eccf50a0613f2451c80d1145137644788b709b926260c08a629303140c4c093cb26f5261e01f8ca886b700fc1ad49818a0643ba4b8c03926f1157634e869f0aba33d24b0c59b0b3235f46c08de492971b3c2dd91448abb29d466c455784fa09dc66a448b86be4ff2141c25509160a0c62a4497892e0eec1dc8960892f125c2aa8205041a155c53089608aaf1e843cc8c44892f155410684970aae252c4b845578b2e16642ab8be717e615745ea497da2622a0c2928bd092e315543d087990b2e166c1de87790dc64f9a2abc9710ac6155c5f6497197b615645e9496394ca2a124b0c5970b32156e2ad8bf317ce1584574455b8ab62bbc2ac8ae68ab7156c2b38bec892f166424b895192a2159468b495195ce155c57144978b2e2ba42cb849717a925264e1942c927f299c51d8397147907be18e81ee8d83005400e80a1011206444da468b80864b1a32dc15518f5196637386d70bbd07ce1dc81f28037006c1a3cc251559092e06d80df0285009e27484c0803315f44a482e5004e067c128824d00320eb41d183b9131224fc4be8961182a21d4891834712e21b0412b81ab06363d6c76a893b1eda3a742f9865b0cb2092a1a3c251049a32843de83471302254429089868033067c1dc8967003225240cf83ad0772258c2be82e5072626b48ed86390d161cb493a85690afa25241728854935b067c1dc92e892c708a410e89628d17067c1dd89ac8033067c1d6801885db21ec48787b50cae11f4176868a955f1cac2b08d90953708ac07c48cd8ac2233250dc7d126b127d624d850e931f4e9c447909c85db0bb432b822b018e21f443a880122464a02013c3bb033d00660148021004e00644c7495b912e0652493ca9b124e256a035c06b1435272e3e0922a938b08bc8cc81e493771c0405a49b781be00aa4d5c36724350e9e1d3898d055e2c442ef4937818202ec42c48cd834647f44668936935311f411591f8934b1cdc3bb44e589ca46224d1c56d0b5a07fc97f4999877e07b24cbc60725b90cbe918832e932b48c44dd4685a4621a1205bd231016d26469188ad28da748c4369498da4624c0a4c2d2311755260e91892ee92ff48c492a4923a462248a4bdd231196903f691880fc87ff48c41ff46b7a4621ada4bcd23113e915ae918856a836348c40d848c7a462231a0fbd23103ed25de91892cc835348c40d44975a46248ea399d2310e651bee91886fa8dfb48c437e4973a462499a4b6d23124c525ae91893ac92bf48c46d54917a462245a4abd231155d254e9188c7e929f48c49a54947a4624cda0a5d2310295050e9188142928b48c48b84943a4624b224a0d23124c124f691890f2926b48c48d84929a462443a3bfd2310efd246e918913c8e6b48c439a4911a462424244bd231211d18c6918863090b348c4849402ba46200aa2efd2310bbd1d761cd893724da1d72053cafd014d215e42a8857049a01b40cf8f0b09ae225a42ac85910a9225e18d8e8a90ab0934036819f112e0c6c42a4897849a01b40cf831b1d39216642b824d0b4615f4128891104ae24a401e827712363eb48088c890be6216444b888b21de10247f484331fbd24a61288f071dea16f4785491b807a09dc7d690110d3e440464485f30a423432488c251049a3b547b48f5b1eda00f4388884490af09340d5806c90ab3a2c13b8eac90a700f4422c69f26f1210e089869f1235207e3e7918a868f09441268369068d1ef6128824d06ce46ba125c1130d3e) (ReplayFast.packedGroup 6 0x211a157c19f055e0e3a092c12501d134ae5438a69151a44e451f4d2594de0d4452d4cf597a22f6428e8bd48e3f1f3c38f4ac595be0d6456241ab99ea06ac0664cf599ea06ac34882b9243a345e9b5806c9a1b0054a054cf5820e34348da908b2322183490e82a91b7e33d46cb80831a1f47849f34d0da6d606ac0364d0b877234260cf81f299eb06ac3d54cef860a0e2a4d2d0111e1609dc7b64583843e0f6e3dc83da86171df44d28582855f0abc185838c99db21642884623844e29ba255c0a1056506ae0d58237010e41e4255819f0c4601ea255c1ab010e120e83c8482805300a42554cdf8b3e337a675c289050e393a0d5c1ab26760de2672c7cf0cbd337e33885630aca2bba66ec2871e9525d61dc89748cbf197c347496192c222ea65ac525172d06ae6af8d83035632d25b6c6ff0169273e4e78204930b1f3c4c243d986ce099a13dc3d91dee382413d8ed884eb3be413a8f5e87b32db41ec8287050a386a66cc6fb100d335e37d8af50ec2081266ace8b04ee3a72666d05102120d34068825105fe00aa665cef9276a3f12662c08d0f41330e9d98fb2996b1f3c32f86949957087c1ef4ca9884625e23bdc79f0ef5329e0a281570055327e80e8f11051e38da52cc151028200aa32fc65f0cc229623d0c0390f41324e12a82690803331c20048439086437263fc3f51a150d1e1a38ca098fb13843e44c79847e0412262cf231c7e0a3c82440cb898a032a63bc3cf122200ac0748125069928ee21a825907f628ea26cc1b109b131d60128c7897cf3a747b092f71ed9254617e8dca8abf25445f38bd50abe2ba2066c0cd267d13f627e93ff0bbd2ec60b98bb093931c1c4e44c738cca4542635ce4b1cbd1f2617f86a08d1b1f24346879f1c09319e63a8bd898b7244444b8378925b17042e686f088b7028c0d8845a8c4705040ca4483863638aa049c6230126117ca09805a80b324b402c403588be2cec01a848298af1c041b4872498ab3be47e7828f1c4d293649f8a4c988b1f243bb4c0b807e3a2a603cd5f069130165ea88e7172d2fb62f78de697a725ac92d467f841e19fa5dfc96b06992ec624f850e975741e40ca482b885212ac4154b4580fa494a52aca5522522d125b8c94f23a92dbe4cb8ecc96970c3c18d812a967b03f412d8122960b05240154af58df61c7256ec7c90d1d2b4e37d8d8292c3197c4b044bb897646023d1c7930f4529d6034826694e725ac1024a6792fa2f52532c143032929861a5830f0699296632c80b09477196438e4a19859215f41e8820505be25ac306826c93af422c21a49d5800610d24e9c40104d9090e1218379067e03a24e7cc6b0e0e177a4e4c4270c21270e23c8b94805f00bc292851b176126d611389ce935b15ac84f499789aa135c268905692d71c2438285de916f332c45b4669859215f4336866912c30ffc058494386421c8a498c71102fe2a2a497c7190e36081248dc62b0bbd23960cf8735108d22f611781e49133335c64f4887908e1e7405a48838c1a33b2436c19f0f9225ac34748478dc620a63e387769047082410081e8892b076c0eb80e8883f125420f8328901b1f5c8e548098dba0caa185c30b0bbd201614482871c811f965fd83788f6706440c484c68f5f06440c480e884df0ce413747ab8f9e339c34a47a799b61c8c2fb86fa8f330c0c015477f835203a23adc11d00551d5e3a687531fa51c9e7f88fe51ec626047d343cd879a0c0c263802a8e07225c404400f801e20d236ac1b10a9d085e01182168d831e7c35c8944801f00dc40587f7001d1ace08a814f0a061f94402469d80722d2a04fc0a3013e112a26ec56b0aa1071e30f83f50bd61a7487290de819704540e3803709ba032a230c08f08c11ac601b870316951a8e0848afd0256253a205c30f058d0bee02481850316131c17d80c303aa102a350c171025518c62ba86308d1705040a882ea8c0b0d9c94945f1884e10d22f6c5f90d09166e2cd82870512394a17dc019098e01240a580c283374ee40cd406980d2019407440598be200ec34f83f30226137c8668af70bda220c444821b232a06f408688f119120bec36781630e5a1ecc3ad892f120e1d5c02c88228beb17d48e645ed89be23948ae8af287431ce41d087788b3b0284074459b9e1640441478e3480d70b5c9004001800201aa2ccc0010d15165e00089968b0b0004360434380020d0a1fdc00107f516060008adc816f000405b455d800229622abc00118cd0fe600083f88a67000449844fd80024fca263c001238112ee00086b2892b000424a449780025052225c001219d107e00086b082470004091441d8002250a205c00110511006000918c8503000462d421980021dfa10bc0011235083600090b8840b00043d740e980020862066c34f13922bd49e640798f663692029c21f072a302c7a2402f94ee145c539400b99be1bc2000c00b0002002c102802f00a644fc63b4053840a014c9d9800b1925014e24b86d50b32165c25b886c805f085c106800b040a00bc2f685f11926125c36a81df092e1b5468486a11a1d00be066800b005e081424b86d500f2014c074884719d6100c44187df0502107c22f84fd08310a0610280790016100c44488f1135a014c1408cdd063e343c34e8d24842f083463e400b840a00fc03c92e1110e23fc00593231a86085c13b82050bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da43938ffc98c726bc3e5876d0b4d26be95484b38c560af20b8c01b06f236240078170848b174c6314171910229ac45f832919960bf418082cb218a013c6cd8485261a12ca027cfdf276a3c1a007cd8906f2006c18e830f0636368415b89af096a003c11f804f0bf2011c8df905107fa1384351404f886a49ec11f8063009e10c416591b90c1605c4530404f99420d1c7c39222801f006c1bc8d890636368415b830f1102003c2fc85490866011c8df8089096e013c0308ce116a63b243ca8e4b0b4e13841228dab9fd23da4393cf9301263fca122c5e904ee1c9c7ad8e9d022609124c9c9d1142a1484507400f917e006c25a831b063a36241bc800f155a0b2a25ac5d30b8a501a007c31d0636006c4408a6b22be22fc1bc8d891b420adc187832d00c612d40449407005a172c2e9800e917f005c8c944b58b8a170400d888114d6457c1bc832d00c6022400b802d001f32dc165800f19410b2e4dc84ff09f615b425a400f803636940318089005a22041bc834f00e2490c0079203059622fc4c984891b5649fc5e18bd710062f626d5cbe90c322fe45d088cd17d52fa65fb8b9f119a2fa26d2ca130c3228526d0c7cb0ee6169a6cdd1851b2f18648294d899a860de400d8d8906260af431593e725522ab465083470db6183c16a89909b13350c0cf8379079e006c4ae93e7155a43143858063000610cc6cb8d89004616046cd831101fa0d1c15483089b3729ac27f8c669b1336241bc4d9786f24f9c5568063218a006c4ae8d43033e0af46c48d97062203f415483469b2f4f9c5568433000605e4385819f14d6319c97f84ff03e6161a6c4caad082605e4385807118a245ec70e8ec9224a0cbc5e485d91421350e1dd831b07720c3c18e8d4306f1360e612860f0595350e19693e7155a1c2c0bc800308662b6c7d58a6b1a8532de8088fdf1d5a32dc7d64d7d88662afa6b5c69f1de9339603d801919c934e618e82c698a346b46284cef9df63e9469c8fda881310241e08cd39ec22f9e13b8efa881316e43018be68783179c1e0840880b333bc72f8cd31df6333c77a8efd1d1601647854d21875a0de2677d3b31fbe09dc7b04c519a92011404489730622338261cc1ff03c917b64e185ec85db0bd41764591843e1642342c9c30d0926464e18990918f067c4634c339b6a31424c1d363130525fe4e1897e9247170c4914929938624a239ec73d19dd18160b6860487431f341d04a1988f648624e1cdbf0031100612a84009367087469040ab88f602aa0bec17d033d23061cd89b2848b0fd412245918b222302314c629187125862658c3292af19546e349478f76482a46fc2f52519036606c8aac8c771eec31d48c3833e255a3d5ce45128d003e19c800f1d164ecc752400f86b63bec737800f21b90d6e9da835b02263bd2197c9fd13862e7200dc07b0d220064325801b0086022403187ab0f9e0cbc34a85cd12c118460ed86108f5701ec00d804301120184031805f1a921a440618d7b0c96191c00c87ab06f225ac5fd85f08c23075c2cc45f18c9601ec00c896d126a184200dc6910c96191c03d801900360cbc37d86d71b05047e4618b1880371a44325807b1a92006c08f82bd252a07f43eb807b003249cc0fb8665178e480208fc3ad00371eac348864b0c8e01ec00c837912d635ac15e87a311be004c0228047086a006c679938f27cd006e348864b0c8e01ec00c80d90be20f5400d90c518e6387416a811f1431237e1bc807b1a9200640448c5b00ba018434b88de9ad71a44323807b0032192c3d5837912d60c6c187831d19c202240238d6b086a000c53593e707aa319a6b5c5af03fe2984639938e9ac32e845d186c5172d1eae03d87ab008e352e044806100d91eae348864b0c8e1eac21a806d00c63094307826d2372352c4c94cc399863bda3d5c7ab0cc64e3c34a843727cd355614282931e95352e86a82611ba1352600a91a081c7038c0744b6f80560abe0d782ae932f13345b7499597aa2f0c23c8a0c89b318d426c899487e3265c1f84d25845e469c381483d81e6200441e4b539dfa3bfc76a8f0101263bb2245c48b16a60d645d64a2f945e2e822c2c09d0b092dbe2698b6e98af1a2c33f4c07a5a6022247ccfe31f4a3bec4298ea480f74b0c03d41aba1e2349203dc1ab00f61f3c62b480586d223e2350c8051c160a54792407b83561a8403d8d49033e301c323864b1a95301e60386a09a9b3fec72482871e7922d65d1856715ad0d261a48e4512211a86350807b03561a4415c921d1169352635082bb0d211a8635081068f7b154c2a884e10b151a863508d490c96191c0d5807b0f7a352e4b58dca9a931a84603c1ab00f64d4c6e546a180f606ac35088b5868e4f9a053c02b129e029a350c07b035636fc90e91b50cca0984154869101062bf48288d5f0f46301c15b896d12ee43f435c831f0d41221645a88af106e221486e92ce9a8b38e41438f14867713e48df426589c212c203dc69100f606ac128864b0c8e25ac17f8301128225b449a82650856184203dc1ab0676094417f807a86770944323833b0f4e09440d5830112da0cec325864712d641441a5860f157e06aa693c289205d0cee0d583690675237e46f940a867706ac19c833b0c960944323896b17f625b449a8d270c21350e27f867092e739144b944dd8aa6138426e438f8776) (ReplayFast.packedGroup 6 0x3541ce843309b72ab43f7439d805a17741bc832d010601f44e1831b061e0c74003915f1612370c015810f01de4ecc68d8f0b09be3a2a077d15f1fc63bec7d288431d4900b61d6839d075a0c3c1bc80ef008e00b2077c8bf1a9202244bb87a519c100b621a8379065a0c6c187831d000e018c21980890dbe29ac0168cb709b6370407744db86360c742198a6b000e1b7c1878379065a018c044802d196e479c2fe89c30036183c6a1859f0582371444282ab0cfa11fc22e8a5d07aa318a264ccc1151d003e7d98ea109923eea003c00f000e136c0018acf0bf218a2567c9d509b7003c0038be509b617e44c8c4330c531fb445d44db800e003c00d86290bee1b8c26d84350fa2018c673872504b24e4c50d44db886a003c31486d70dc6001c00d8cc31b8a1a0c26d8c2500d91d265ea8a0d08fa2f5a341c60f00d9136e4c880e1225a26bc0f784da8c53001c391800e86f718a497e4007801e006c3a48007001e1a0c00d8373151e006c02380b10f4217e44e1805706f52b36791828920911e866a488bf12ee2c72393cbef05e22e72341c9d5000d100e0119316873b006c4404007801e006c3a480068427023c3d040598f8e335a003c0070866003c02c85f906d2006c109819f057a18ac1bdc6fb137a1942109c0e5056e0eec25985490e4e2d4c13b8e67198a3d52003c2cb001e02c402c808300fa34f407283690e1e414421a908b1982001c127862b03e62b3c188839d042612dc82284470d060dec159439d86220adc3158cc10596003c1b9870f0036100c12782b301fa0dec1ce44039b5e093c0f98dc5055a0294353840317160e5c1cd8acc959f0adc1b4832914d628ec27d8cbf14cd28ee1278129272a25c6156802a8e931b8c18e89ae8d0733bc1ce93b30426134c785439d873a33ba314c4d3099e3f72109c6291cbe3c2c1098efa8c534ecc73789711fc5016600c800f00b21b8c324864f19b1016600d80ed00b112066cf8e8a873b4ecc8fa40a7959e2bec1cb8ad880b3006c02c80a70c563dac21a40a7801e016400d8369232222fc6a480630866022401680451b8a0b2c00c862b0cb229ac05386830cf2457c44282b7065202c4a08829d06d20d3c38786510b8a0e7418682a70e92167c3e88a3b08ba286c240862918862ca23a4c3c31b5e00341a783350212100c1ef93b510ea3c2c8ca87490d3623b202cc00f06d2464402c494f983e366426b900c811b3d947f38fa913023fe202cc00f0e1e18e400d82bd011a0e4c18e830f063601642a4872716a609dc74e8f6d09ae21c674e8f6d10a63d6a364cf67201209dc78244dba1e2305a201d15f02124ecc72f8f0b18ca39344448e8b11e20c446b586c881df0424187831b14d603bc201888911e200ec13b8f0b26e63bd201dce9d1eda4efc7ad40078596334c6ce93b31cbe3bb401d800718c904266698fde81df3c1c7ef9011192a3eb2046c06308660224165802d008a03bc6d78cd31b3a4ecc2038e5f1dda3a2c446808d038a136a077c31d061e21c453588f9276635ac8ca40d18a522ba2007c00f01de17741d691490f26067c11e8afd02120344a05838d0606020c4a7428193363efc3888fc281df003c1d682bd0c560a045da801b01de4aa419540ef801e0eb415e828107d21e546a48045235a25cc07748719e164ecc7f1486f928a0b7a1cecdc31b5e0ca48af830d06f621c47378efb1d4a13cc0e2883310de0e72438d3b3080e397c745888d038a21c41ce4dc39b8639bc01b8ea49b874ecc6e14dc59e024ecc7ec4dc194d637026e1c03b1cbd370630c80a68503003c1b28dc101df003c00d82b722ae18ac6e18dc5050203ba6e2c01b0ca217048c880ef9d924c1400880ef1b0d370e007862b1b8a0a0400783ad0f9a0fb40ff801b117e352400c93e71b86468c165898d008e10a2140c7cd075a22fc1e591ad26d63cdc140839f0aae1d841944dc5803619442e085f9059646446e1c95d0c324c147644dc1801e36fe1d682bc9b7b2bac570847715d136e602b9223004619426dbd30112a536ce575861915d933be7378efb007233ba68dd3b308063c2c68d8ef49b5f3be49d98fc49b43366c1654d899eb63a746448f6c999b456c2004ccb8b82172ca034c7d96a64ecc7ea8fd71ec23f640498f8e98c72f6430c8bd685973f7c9d98f0682e314845e8400f82e20b2c0078c5180da41449b590e301aa1fbe3f793e682e30b2c0b8800f08662ab4023807d27ce157690787ef0f2a03443d544b3a6da01849b580d505b905c6007817106ae10d40018cc2881309842ef417186c60b2c0078cc300062ab40b893e685970b2c023808900c2003c03642cb801e006c1b18881198505c611f807d241e1e543f780d5010610d46128ccc814f102438889a4801f36241bc83cf0036003c0cf81710966029c18480450c5619442e085f924f608fc907879515fa41442ae90d0814f006c25989af033e0b2c2fc8047237e1524328807d15fa0ff43158c7d014d12ce11f83cf0f962dfc011921313721c2c2c042cb847e3874194833d06020bfc1658aad00c6020c6664171801e067c6c48379003622046318171235a0c446288ca10f2a1e744dc90f5264e0c24315896b0bf2391c25b804f096618645fc8ba107362bb2259caeb17ee0e6c5cf4171803636240078c6302e217e402391bf180212cc32847279fd2)) (q (ReplayFast.packedGroup 6 0x1bb436e87db006a049202fc3bb063a211427c405780f64b2c2fc82bb00ae4fdc70e403b800e010c04492d3001e00ec89a80070086352400c843304661e54687403b800e010c044806100be00ec285405f800e010c04492d3001e00ec00d804f000e010c044805f086618445258abf06ae3ee498282810bf646fc273850f27cd00ee003804301124b4c0078379000e10cc55683cf0c22292c9f3402f946e311c23c8c10801f00bc03e800f0c5a1b049a2835713aa4d1400380ff0202350401d820d033e2502360c62d001e001c01780ff020201f403d83cf041a4d144a0819f05c600ea316c00f000e00bc07f810100fa0c6c0cf862d06f20f2c201462d801e0c6c0cf8007005e03fc080807d079e100e1068940801f275400742cb800e03fc080804307a2270c4298099005603bc0f7c2b506450496441924322a2456c10241218c5a488c44186c0801f00bc0079345005e003c1e5800701fe040403e804306ca02e489a83ad0c3a067c3ca8941024633b49f340ef82420492007c007005e03fc080807d01de013c01d819f1282048c0f783571f66003c9da8ef683df067c4a082ff064500ee003807b057600ea077c02f000e02e405f80ff020201f403d804306f20f3c077819f18b625040748123035e43140f78da1110907be1bc83cf000e00bc08080ff00fa03bc0cf89410246431417f80430172316c3fa807b05724eec19485f7080636e435381ef255610c463e40ef86f20f3c017800701fe040403e807b063a0aec3f288571282048c862884301de0b2a42bc24d10ad22167e4904d1085215e08493b310ad21c64e4873486b74ecc7458f0503920d6a027c3cf06ae350201dccc31b8a0b2c027867d007500be0038043005d218e376832a90a712cc6564845879e24443fa80e9034e161a421ca8917c214845fa482f941a2f5c5cb8bc30f86253227fcfb309aa3a82078c0f109fd0a664178298907f011c617482fa24a284c23c8bca85270a4c69d47f784624c3a3f2cfd91e0240046968ea8892f125c4e946df908a3d6a366cd271e291a8e237846d260e08041078bba8d3b2604781468393a22a2423e8a868cb313fc3a444fda45a13f202bc5cb00ae490a316c5dd0fca21ba314ca9d051209c47ba461d86f234848a446038f8e1de22dbc3cf14e515768208e83038a3afa279c6fb0169136e316824688c335bc49340598c9e0162204c8f9276a3a2c77a8c9b1e150f8e5c89306873b19244b582b1804616020f7cc25086900d61558408805b1c249214007800e00b401a80839566264201dc9c1137d00d601a802d18a201f40038047005a15746be4035800e011c0168d4a800f001c41f89d5007600d403e8083005a001c8ed886320a210d40f781ab0e0235dc3d582b1184907be39184350d06196201dc02d006a330c01d8007058e371494492af005a00d466188bf003606ac380839d0fda1c8c16587490b161b5c0f7828d23023a421cecd49008a46b44b9403b83561f4455b4035800e00b41b18862805f47fc044402d800e34e400383e3007600b41b98035073a02c400d80470f42000c1718d3d0c5200bc1788461154a2ac2230c51b13d100d6016837300760da4003839d0816000c05882c10036011c3d080e50e1e136c29584611972000c2db84f31e6a39947a180350c823cea2dbce631e7e3cc401a86411e7113ce2f5800309e6186c2ff86030c02464476f44f38bd623dc47a88f111fe1b342dd938688c3118401c803d0512396a230c28901ca14ac2798e8708c2190483344f38bde437441888ff05124de442285bb202a1a0431f44db8006136c7998f0f1ea63a647a786010bca4efc48c87e31972186a26dc2891d9e41dc4299016873b275401d429994222f2423d8bee842721c413b8ead2022214c7d6403b800e00b4387840b05820b1c18e831b07461b7c21980470162187407287ef0426330435193bd09b619f42f1803b0b6e187c14c8efe842700b4387800708160b1c18e831b0dbe1fbc21980b105820e8c023861d0a56414457e807d1a7a0394908839325124abc1b98369069e006c038825526d60aac4a98b4b0912291c1094299853220d441787f70fc6186c33e8e790d3a3fd214cc4f321ba39c473c88f31ce5084e51687bd17160e741eb887910760a6c14c867d1cf2084c7fa461d9a9222fc044897700c24ef415986a30c3a136c01d867d0fdf3aa478090011f52135c429403b8bc618fc48088fd11e21f8c01d86030c351b7e8af830f063629ac47c93b51cbe3c247858ef527ea2d92351c297201d18a637f930b23c241446a44297852e3c221cecbe915d5091e5b184932779071e5988b2d0a522942016c02d000e0b1a077c67d009f3c249d98fe0805b00b400d80ef009e00b418d830f000e071c8ed8d21068e414402393e7047e0ff435184e11371071e1d6804f008e0224030805f117e3524219802d06360c3c18e800706f22984196834717f61e548f383a305822d349de861d09b64f9c2cf85a7038e13848c041c78bc60e7431f8ec911f6240c08688b31b1211fc12382770c0645fc77f81c71e05136e7838ffd1cee22c47f9439d8cfa3aa480084d70119013e016801b009e03be1d68a8e809f0eb41bc832d06360c3c18e8dc301de457c535804f276a3c2c77a871119ed00b61ce8003005a17741bc80d509b50e7601685dd06f2) (q (ReplayFast.packedGroup 6 0x3ea3d4c7a90a210e761e7864f073926fe0cf864f0e6a1de24cbc911069921c63cf8870899f333413540918122283403b8a8082fb265c4df817d099a133c82d4997932e05f483a84d320a926fe26684cf207d24060b785110f2a2402289c379218a249a27ec2552116331c289879509f9265e82584d32075264630c910c930306b42a649018f3a1e944e746d98e9224022cbc6d90ec2165c4c6497d86ea001a3d4c79d0f4a1ea44e7493fa60e422c170491986ce001a481c2e121163082480cb29141a2d5c5ec884917ad18fe5ce8d8d15d10d0e0ed81d70685101e203863e916722cc4e248f98ad6154a47bcac506be0d4456548f599be2cdc5f946958f361a52479c4c324ad22fe4b592469167030405d88971709167604e859c8977005c25d489580f628d2442cfd31fa21d347e64125824a280a26dc0a509b5215e3108ce8880f434c203485595522ad428e8aba90a7319c98985250a462a2a3cccba1173a14a4537438b9c761e641c54845a5a609aa417c57919f11fd626380c28fdf2b8c5cb839516ed1e864ed8a168d97287c3658a270a3228c238dc6651b6d1c660538ad10a4601f2368c32528020caa10cc14504310a4614282911c1d1b2e291851714551b0656886c10a5201f2360c93f149a29f41ca8a6c80fb2b5403e41b9803e06e2352ca8913a211ec53f469d92d60984923462d82de2ab49ff826c8c3b08048fd46118aaa239a2ffce1f1c0d0a2e7808e2d05163ee2170c66f01c20b822e4ce251dee0a3c7df41b9803a06e40344559838a261a01dc03b087914ce077830c8a1f01dc111880289934cb462444bd841a378a259d39509f1100e36885b50d950fee344911910810fc611293a087b70574582435b8ab23c9c4d488dd03ea232c8fe42e38f120f6a166d0c521161434287860d1a390b2e48b846c82fb0f840be861900fb01f45b98399178101764ff805c84671b8c908838e8427265c1f841efa0aa4ed47a5415f97022e8c1ca8aee814f057c0538baf07322daa0bec3e10c322b5202ec5f7128a1bc4324805c82bf029c1cd8395170d049e1d18d74824b28cc1cb89f6824312f426b8e928237046c83984bf1da1046e25e84d71d8d045e4fe847b172900be0178117146611ec607411788ee11f450e41018dfe008c3e38733040903fe5cc8a6f0a422e8207ecbcd178a148453f40b7816e299a02cc64900b102de4be8bdf0a362a1a048c82f1786283423d8bd680fb2b5456f405f8602476202ec7670ec216da02bc66f2085013e3ed83fa8037081c61c400f8362154a003c007001e006c08092f5001e006c027805d000601ec02b80b109910176007805f0866017402b872280bb001c00d80ff020201f4007805d06360c7c0cf936f0805017602f8433001e006c69e800701fe040403e804f0e1e010c02b936f012201744a040918b9246fc25b885480bb02fc077812306520eec02e84b70b16253a02ec21300b9017e02f804f00d9017e00d8007017203fc080807d0152017c18d831f033e250407e820d1aae22546b38aa10121017e00d800f1a7a01f4027800701fe040402f8007017202fc07f8101015202dc38d8719063a0c4c371817d0b16250459e81091c8e3b141ad40b7800e02a405c80ff020229ac42a8941167a279c533405f896e1ba49e084fb024621544a0401b800e010c044801b001e1f4c11992d280bb3bf476a869d1de9006e00d800700860224031800f00ba352402780c31442015c05887a108e60a6471840578dce015a027c00700860184044810101fe4db4126894101de0834007804f0a6607bc259404f800e010c0308089020203fc9b6824d128203bc106800f009e12cc8c8908b056a170419480578dd222ea027c369001d00ee0af8c24801f001c01d8101009e4ca4007804f226a001c01d84330086015c05c861d1a421e540cf8d0e80af0d94027c007007603fc080807d001e10cc021804f00ae142c03d82e301720de45568c770f2a1e949078cc114f5015e01d807b009e0b8c00380ff020201f49b68941041a015c02f82cb26d5017e003810101fe4db403d82e3128203bc10680b900860d243d28709248607bc9114057800e003c219803b01fe01ec02782e300fa2504080936d06f20cfc3fa820d024603bc5568057008601ec171894106f20cfc05c80bf00be483c1fe87cb185e1624194840d056a0484547405f924e017c53d840d057e0ca436e8034809f02dc03680b7009e001c01d80ff020201f41268941041a048c077811706ae4dac25991911d423eec7d083e3057219042ff86a51dee3f047db803d18fd045e003803b020203fc126807d128203bc05c800f0866010c55682cd06921e543d28709241e490c9118035081a249a05bc007007603fc080807d001e10cc02180b7023602e41bc8aad065a01ec9f3920f07fa1e546178c770b9209448df91ef096e138408b411b81720de455682bb033e31dc3ca920f27cd02de007843306f22ab41e7832d000e00ec07f810100fa01ec021824d06720cfc05b84c701d200ac08d81b1024e049490783fd0f9630bc2c484b700ae045e08b91e6835f3ff467d87ee822f210c08b8ffd0c321fba08bc67d2102404480181171fd10496003800f086600ec021807d049a03fc1bc83cf02020cfc07481b1098e00ac09381af02362ab403d8057124e351c02f82bf1c3a) (ReplayFast.packedGroup 6 0x1f341f681ff0f524f9a08bc117173d0cee00b804d26e10c2676187111d8106be8938ad6824304847a484bf1d3503761869395002e0cea065c5230a322f7a02cca932166208c061404f8032013c9b780b100b203b401485f906d202944e3897d0b45029632880ed048a248c06e868480af39b47518fc71f9a032c7e5404f8052128c2198057056e013c18480190bf20d9c1dd9407096a332c187854923220b2c4918b1d014a06ba251c057056e013c18480290bf20d9c6658c1d249242cc22cc2690b4502960528bcd142a11ec5fa42af804a04ac2518458814b36ac38885b080af00a42fc8057008e46fc0278191031202942d59215261a19443cd862b0fea0af2052c3090652013c1b380290bf2015c02391bf00fe06440c4843302f6006444080a5057a0f349ca8d9309f20a6435b857f284e0aba052c32900320ae43158a3b0ca2364c27c82990eca0f8c05284d908d9015e2d1804f06ce015c12a8cc706120ca4498806123224dac441860901da1b0c2c084b292630d9c95f4917a11630844f348e9936e245c856475d897e135c823404f80ae00a4184875d06f2013c46cc00705b710f461285a2809f103c2fc86510c5603b498b83cf05b642cc19c8341067e0824100893d009e04ac27085a889d333ac274475d87760de400383090e6b38742d145b19f2a3db47f680931fed013e027865089d33a547088f4b12623d32048cacb1b1d015e048836700ad065611d819480af00a42fc91bf008e004c02b80ed04da168a1ecc23b26a9015e04880290bf246fc02380130612015c1ec85a280af17e48df801525960eeca08864914ce46fc009801706520c342e6826d008e4e5400c82df1202015c45d4091805217e48df804700260c242d880ed012209ac2d1409180524b2c2fc83090b62194431582bd07720e4c1bc8127069e0242174c8e911b102462fc86510c56480c31c82e909d20242174c5f90ca218ac901863905d214fa2d8c379024e17e48df8017002a4b2c00c86490776017c4b58e1d281626344a289c9230229542894583a0c63cf47ce906b0b623afa274cc1f0b050ba639a84e90ad20ba22c1c4e913b21d744e6872d0b062e824ecc9d90a4e2fe2174c73509d21d745458dc90262273439682e90b061ed45de49cd97062dcc5c78c5313f51d7629386c50eba29ba274c4e90a4e28f44e68a4118a6292239aca7d152913a64f18adf1616314c57843098e6a056c184424b849642b2184c73502aa00a439a8309003202c49e08059000e01340a485f90ca203b43158a13138e168a184c00700521cd4274830901361f9601d85a2861300a439a8379061218ac27490c50bf2194460093e68e6b1304014472185aa099a36ccfcf0e223f4a0e5c1cb27a51ade00c824527260b2c14c46a3a6da099c16a812312a51a664db8472805310d421f842900511966223904519d900a63038375087e19643038085032206240c7806300520c741898019280a4aa431582bd0152096c263802b018606a45ee84e3025519663038019087e000c0c78085032206240bd806306ce422c2dbca6b22be2ac42db93b51e163a2c783871125ee2bdc61d8a630d323bd4781810f061a0c3c51d83cd0579181e003843e8b6f2f9c7ef40a58cde067c3cf866b01490abe4db86b708dd029615e80a508de1a8c15789b6805300a421a446b8032509c35b4029887e25f421f842900521f2c90a80068853021c0034029887e2bec014876f0ee60dec003818f0cb21f92014c64f0c9200642db87210c0e1eb43d2843f00c6001c0c48191010a00a48e980c3105606a423590d0805310fc32786490b6e001c04282bd00321c8430387ad0f3e018c2c2802916de4802014c7a500ae0aa401484288b6f006457d83bb0b6e35746a9930505321c442118d670db626322dbc019087e2bec03186490c9e2bf4003818f0312064404287350572131c16d80c3035207a43b687650ed615fc53585b70db11cd621f8007010a2bf403180190c9e1cd414c8ec895fb24644eb4afb800610fa2cbc7670b2d1cd615e842325da1cd405290ad01b626dc157940a95b31f2c9094ad5a4a20a9c93e4acf989611ec6094aa189c64e7252bc51b173129563e583d110de160410085ac94a729545508a5314ad2a8652a912916810b7e55082de959707240e58e58814b067c9de80a516dd2b1605f810693d727ac9a18b2288d711ac074463d8c7a4ef22cdc59b1ea22d3c70b4abf9992168a16cc2eb05b12ae614a82891c212ade05082bc956b190415e4ab19daa4ed47b0487190e2273a529c51d0a52294a554c0bb0182256a552c76d2335299611d8a6495431a2c9244a9d852a0a247064a9598962f0417a8a3894fb149c4ec4a7381da2112081c23f020529b66e7864494cf30cc3614a61a4062d8c6104a5d8572041a526cefb1fbe0a3c7144a4785ae30920a5c0bb0182052a519c2ff131a10ac4a04a3198b62efc1bc4a278ec21d9c36d89c0843309546638218829708bc0a5895a81c73a740e28e6680d301a419f80e2933315fc4cc4a1f841208040f249d9952a276453e8c53157128766a88f011ffa0a3c7164a138cd227fe17590b293ef3c14804828f1c5d27a679293b52079279e61282671832019423a48ef8cae23ba4dbc0db136d276e3cb8d7e93ab1e546b949c5895a460463a8d58938310044c640fb8446)))) (q (q (ReplayFast.packedGroup 6 0x6ec4638ba7015215540fb87b1024a03d419784530db20bbc108ca0f0a3a2842092c0f5065e114c09282ef03ff08a499a80f2824b049428e82d281eb364c6bc81ff142a03d41778bb883ff0c243888d951e7d029e00383d10312063c0c8880d0fea0af416a8211184e13ec05384dc82af2464003818f06524e540c48191101a05ec00c936b02ae469c015830703fe08462198d5f0be107fe00c85b7184e13ec1504157800e2034325801902ae46fc3d184f90b0e06c42a9846b09b20af20c6c00700fe02143d1838a82eb315c9024157984e13ec1508671014e162c7e640eb84260a8206cc5b101d6235c06c8175065503662d880eb0b5e08043ea92411b4e455c323864b0ade00641bc8157057a481496980d9030f4e3c679843c82af192c8ab8da706f216bc0ff87d5271e07dc21e8a4717f503ae06680eb024f0d9c2a740eb81d616c4323864b0ade00640ab81270622012410c8a4f0185049e2d8801901d6055c15c873d12da34142b78329024e0de494a929703fe161c8d185b282af03ac64282da81d7055c1b380eb042206340248187029a0e0c3fa421185720064108924904ea08bc5544275a5a60b72075c15706ce03ac0aa84c1157d090e84585a281d716c440686470c9615bc00c832922ce08449249395117a0cec48082430b161b2c38c80ea848716c4194939509f213ec2c392bf057a18f434b87bd28161e4c3cf80250aad055e2d886470c9615bc00c85cf0622055c15c821924ae4b4c04b8095240a12741bc86c1079e0d1c12188b714a60b9413a449d857202541e5836505b9086602483111af6086405d8a3082af15bc2d885cf09fa0de418886470c9612740ab815b0c6e249c38d80d8893b1b0400c837912d60af42d1833f27ce036456d8511006a131424e84a70abd13f61b2929503fe191c325801927ce13f42d145cf8ade173c39a83788b9f0d942a7d2bf0b450cee19493950aaa13e42af86710a9e309c35a833b237d16ce6c084f9124d152e17782e5116a2c7a22bc54f0daa152c05192b508ad03ae7e680eb1c7d16c62b7802681d703ac740456f803215bc2c0c64b0c8e2b4a2b7c72308d2013a1a4c701210e0d2401289fe8abb192c32386fb0e3d072e50389fb147227bc4f1872d118102460e5809111ed14362fc84c1237e02140cc44f78df61c92275cbff144a11ec61544dd8c52391a235d2d308d512d61268a268967270c43744a381be4b02245c0650e410136383804c890f02fc3fb44598ba22612223c2510eb51056127891a87ef0fdc20a442b8f82340a213c5c5105510962b584dc879b09441e643ed897e1aca1f4c4d513110e9e6da83a685970b2c2378307136d0f9e2128698812302442ae41cba03239ec813902d039640aa1d0c5b305c10dee5a389fc804f0064013837b0052013c1b883650bf2001c1db80ed014a11621bdc02722fa0ab21a5c2eb060b251485942d9845e0b62180d1a712b10b6645991a7010a1c0a16bc08501bb01fc015409d813a0af2037c43509ee10fa013c06f048a037400c82d70052009c1b285f906521944313862b1b7e509c969804b07160c3216bc2d701ba119c03783e707d207fc3ca879305b20af431586510bf2181a16cc32b048a006496982b914e601241c5834b0da101be06e806f17690b5e06e8467000e0064066802900de0d942fc80a484df4724201415182a240ca06ec04f01ba0caa0bec6c50ff10546389871520d9037606e8151060a09bc027832505fa0c0400c8155098205f416c82d682fb162c0be8671014e406a182c36301ba013c192815105fa0c0400c815509820c14324864f131a22fc3078434860b162c0be8671014e3c8c14689e885b31924327869d131905460a8826e855b001c0664151855a013c0aa84c102a20b5e58e8a9e855b03741ab81550982122c1568b1d06f6162c3b587651926173a156c35702a3013c34583d102aa13040a88325023a098421f40dda2ae0374137c007009e033206ed135009e0cac00c80dd01da013c90a879b055a021403f8795047605540a0802b21060b5c0d8844b127a0bac3c28b1d050201f413742d78b1216a2156c199087e377c260426f971a3ec206ec7cb22aa1f2c90a80dc84c3006403f82fb08962adc01540dd9802098402787cb00320cac19280dd023a13048de8a9f0ef214fc2b784eb090d09860278c0100320d5c06ec64f0c9225ac8c7832b2536227c223898d0092502c336826125ad036606c8aad04de0d1a037c04f2216009c037804f06ca00a43e689bf0b9a0e842fc80dd065101be02783650f9a192401383cb003200a42fc876500de1384194937f096237444e7866d05ad01be01383290eca013c1b287cd079600a42fc83ed04020ab403742d79832168a156c019004a007c18394270606274c437940a80df00a42fc804f0f9a00641f681ff040207f41b88007084e46fc2b9802706521d9416b9179055a0c14015898d0856100403742d7809e0dc4003802706520d941e58557061a128c33782d71a6200ec16c44a38b9a0dc4003836508b10b5e00382d70b45109e02783710f9a192401485f9081e00641f681ff0f52249a013c0290bf2321c0ad804f075a009a026c4270a19009e014804f009a0f2c01382b925a6030c04a837106ca001c16ec2dd0b45009e01485f9009e4f1c40d802700320dc46df862b0ca2) (ReplayFast.packedGroup 6 0x193402c400980160c74004400f80fe256a004c02700160c7402e800b056e003c32380190b021e8c6d3831b06ce02440c8800900c60b243329141240a480c5169121041215442ad858308a60cbc10882ef20121c4480640638012003c048808500fe06240c8800b06ce0c6c02e864b02f64dac764808d237e018a046c0851abe00642c08da7226613e421985f1094a12842ad808d136e471a046c08d08a500260078091010a01fc0c4819100160c3c1b3831b056e191c00c87a31b4e161c2c581b100120274639936d13fe29d204ec00f010a01fc0c4819100160c3c1b3831b0f46357c0bd8019013a10d400185b6813b10cc27080a68013162c15780088123049c007408d9de21c447a58f8504e2402203eccdd1c9d018e00c936b01d616da02ec3ad0015009e013800a80b30ed43b7804e804f0eb4027400f8016003c1d6831d009d003e00c800f00160c742c0400f80160ee400788d7004e002c00386070c9a34841dc800f06360c3c18e85f9056e191c45d801912d60cb42d18d830c1e25b44d6855b09d23eaa013c6070016348432385f9000e0adc00c85a3087a0f546c1400f8c0e00642fc8647001634844b5864d004e46fc2c58013001e4e3c2e6866504d6001c1d693ab030d009e0058d210c0e13848628007056e10f46c185a2801f1f5432581f68017006401385f7001e19243b08767001601f402c805d011a018c286408d813a0064013800f00b217dc32487610ece002c03e805d011a2a9432683d128361db425a86db12fe4bb4259892910e228b44e2829904121a2c15c8d5917ba024204ec00f004e006400583d10b2e10d203ec6d30df60fe202ec007001e002c013864d003201f402e8007004e003c02c941b06ae12d413d407d80160f4400780270032165c21e4059804e003c32680290bee1bb425a91bf008e168a005c019004e003c02c800b00fa02363b387610c9217dc5e988bf0d5a270203ec00f004e1d9c3b08c93001601b2031c0270dda003a005c05906ea003c02c80270c9a00a445085f706261bb436d92cb237e0054023940b22ce002a02cc027001e19242fb801900c613cc00780632836009c324864d0bee006458e860700b2001c1ab85c880c7009c00786e3001e193401480270c9217dc00c806300b325ac2fb86ed096a359402c40638c9a00a42fb837906261bb46588059a59634348df4057825607f40cb400f80b2009c2fb800f048a03b420a806f00c60af40248319280a4c5c02b801906920294134807d04fe252417d407d804e003c02b8059280a17dc12280ed082a01bc0319317057a012418c834900320294134800704fd01be96582bc80c7003c01385f70ca2189c02c9405048a03b420a82bd0152096c02b80630d0a08241008c570b3210fa031c2bd064600641568c7b05b201fc0429243284e0e2c231830c80b3009c02c88a102aa01ba02cc0270bee1b7400780ed082a0af402b9317272619443138063081e13b402c801900fa0b64156407d81da105415e8a7300d9018e19182bd003210fc21a80070086018c16c838b284e23a418689ff27ca434202bc00f0052009c02b92cb135d015e0078029081e009c18f85f70dba03b420a84ed262e0af402c84e7096e0c4c2a487e5000e490c219940d08ce1adc58e808c801f003c02b8647004e17dc00c87a70de224b440b807d087e001c03f8d3304da01b203ec4c10645003e00c802700ae003c32387a709da235c20784e711422f3c04e819905b201fc6af87a308ae156c06c80f505720e2c03e40f58ab603d44a8807d9aaa3f34804871500f903d647b8d550d79036681b8fbd05123c6204ec0570559003e02b80190c8e1e9c013843f000e01fc0428da702f612dc5e786dd02aa25b416c8d5f0f4610d4307842300061e14007809d0572509c191818d0619027635e88f701b1003e00c84e30b0e027400740d99f723efc7d88ea11f6639ac22986170ab1015e013831f004e0c4c2fb801901b225f4003808500fe06440c480570352469c5ee802b154204aa02bc0d9000e02146d38919004e25f432385f700321e8c02b892d273a162c45d919108ae000c2ad86c880af1e8c06c80070312064403f8085101a369c48c802712fa0c4c32385f700321b744b6893503ee46cc3cd87f5057a161401582790032001c03f80850056043c15e84b705660f8c04e80091726156c02b80f509b9015e2ad82bd096e001c03f80850d4603d4566805681eb1e8403e8ad10a3a4cc48348f3d1d7e3a0c30b8c6081b3009c18986470bee006406c87d522ae369c9c78d5f03ee198c33286ab0dba1b5c04e837901ea08d454c8caf234e0c0408e80c1132d03d63d187d501ea124c5a1838c81eb369c8ab8379271e198433287d5003207dc07a858911ad047661284cf27ba10e207ac01911f2081c0da8bfb108a502a06cc12701b203d42d180270bee10f48458369273a144a07ac02700321b744b6843d0c1e168a06cc3650fae49cc3328b890b4502768898ab4804f15bc04e864d004d029e35c85f0813b0364003808500fe029c192832b023a111c4a4808505f6027413040a781b2001c03f8085003206440c781890652029c1e6830312e20af2053c0d91232001c0c78329272a06441a7807f010a16c44068da702f601c4323864b0ade00640ab83d10cca254c0778901021e0c1c06280e1014e)) (q (ReplayFast.packedGroup 6 0x1bdc1aa833310f2249425d8a450e2e2dd435d84e90efa184431f44bb893e365a253c70f093e366c25344b5893e414c10b8a69010e27cc24b815f08fa34fc31f44a796d20d7c3878b69042e29a404389f3093e414c24b815f148a2dd427492f90c7e14745bc449f8726125c267815e842f127c0bd849d092e057c1c9819f094e2b241bc86e30f8e0ac41ca84b50c7e14945bb812511b6193c32480090df6085c1e88cc704ae2c4a25ac49702be127c0bd84a709520de2253c49f093a125c0af839306d2461425383950a5218fc25a8527001220bc5bb44b5892e057c24f8369230a14a495c863e894f129c24f836902f61e6424b92b902bd129e2609053093e0da48c289fd0a42143c5cc92f91729127e2539185092e057c25a86ed093d12d624e84b5072a12ea27dc32b11e64aba25dc4f90726125c0af877d0aaa129c8c28b6906c213ec4f9886d20a60ccc43e88e3229612ec5bd44fb894e46145b4836100f6414c6cd82f11f7d13e62528008894f125c0af8393033e129c279c64f0c9213ca253c49702be0e4c443449d893a277c2538aed09f234f457444f989f21fbc24e89df010e4e9227cc49d13be021c51f84f915ca125c0af8db10a3e18fa27cc49702be129c2c78aec894f12744ef8087147e125c0af852915d208fc2538b7f0fdd129e24e89df010e129a278c7c307860d5437b93650665127624b815f07261274267c64d10d9129e2938a3e893b2b5c24b815f094e0d3c1af83510939129e56b905305ea08a424b815f0726129c8c284cf1b362ba452284f115c2245431c882f0fde0d1428c8ae4894f039425344f18caa2b8424b815f0e1e13a63e58c01242a13661a289b8899f46142948a3f010e277c17a847d092e057c1c9835f0f1614744738ae115ca1554004929d25b5131637187c70615130624b815f0c9a0ac48c283930a4e1fbc37683f8896b0ac48c2849702be0e4c25084b5097720bc24f44b5856205ec3cc44a180121284252c0870559128604382b1092e057c1c9819f06f20e7456c84a10563125c0af8393033e1b8c2528847234a180c32786490df602d41b4804f05620f4408f8cc6895334f4253c0090465129624b815f0f3a26f2250c0870f31127e29387ee893b2bb44dd8ac8892f4e7c92e8ad6892745b4673849688a709d427084ba865f114c1af832e890713440e4800488c724648c844578f663522223d0c1000910e62148008881f1cb41cc873e85170bd463783328037067c49b801a83e726dc9194081877e020400480bf03e64f1c46141f38102002405f83bf143e26649bf8ca2810302045b085fb0dda103a040c3bf058e02041df877d03be489c21c9105033e488440381f281030efc3be81df244e02fc346922104b6441420785c322120a2c14c819f018202ec44b85c12196076c21c895b0e06020403f84ad005604fc5928ec8851711b48568433249107ce19491df01760304145409181f22a6c048413f827e3202005c3bf033e07cc1df800a807f3f647ff8ea91fde00fc64744398f2a33f221bc009058d10560058886881f03048df44078f7e1c5a1fcc69318890f9638684ad0f910f5601c80331bfd0d1e33e8406868b0d141a343cf80f602921dac0090d1d0e2e0bd800687070bc41ae83de869315549844347884210dc9428472868b10843cb8a6c8677021c0038106866b021c003810a854b1884152432790ce3052192d2ed14a108b61168b9d044a2a1a116c22d0c450c7e3cb877a861310dc9e7866b0cce25ea181c429249d0c062b6849b134616b43ce8d7085f701ec00442dd9f5a388c1478ef485b33a2c169cead051e38020bac34102e90ace30c8f06854312a42c44293847e493a148c08710a50a2e676892684ff17e4014427d8eaa14a458742798f26483a13ac4e1237d09c63a88757202509ae805874f20190986284860b0d5e1c3212dc7970f3e1dda122c16907c908663c38716805b0d14016925a810f021c10c423796c60afa10cd0ed0906067c0838219009205045b84219846e2eaa109c4f12411081e39c81f78f961dda0e5cca1255610c20dac2f115ad027604e8a4c831b2d8c48b4187a0ca3d1c74288b120e105d660d820482af0d1c2184127a6823f0481c82891e3904966d18828823b30845b182e080fb2ae403e40f597da3c242f18f0681d7418482e8ebd12663cc206cc6c901b23d2c1388f8481b30a2413e8ee4814f19d469a4091866a02441118a0280d3006448880690699024619a809114ed02960048690813b2a746b64025804a127c6764091845626d2046c0cf1276282a031c18f000d0176009801f07cd016614582911a89002600583bb0011009e01382930d99009e7fe8f01051a3ee2004c00b00b2001c02e92150f2a08ec62f8027001203b48c8806c80bb0024036802701da09140058059000e01fc00482b704d6480c62b85ed053210d40018dc480b30024066402780160ee4323864b0012002c15b801900b20c5c190802717a606640ba8d1680b3002c323864b001200640138059062a05545e984c113ae01b202cc027003200242ae800b07460eb4326864b056e18e40ba8da7064e0664042807f02f600640368c73184a099c21a88bb05fe1a6402c805d0a960a048f8405d946a0a042298d9309c23fea02cc05925a2072a02cca350501009e15680098016009c1dc8008804f) (q (ReplayFast.packedGroup 6 0x364511807b14a20b944e840e381b201ec50a82e51661036602d80d908d2119c89a895c81b30b9c02d846908ce44d40e34017802e0a84288406da54228ba02dc895151d001627e80111e0e1434002829f0211001627e80110b4610cc7f4800509f63e4c7b48007010e3b240498ff305820afc1dc809a8023168c00380870012004400282c0802300442d18007010e002400282be8023080c2d18007010e01b4021818903221fd427e82bb052e078c06c8ec91496168431c867d0d222fba002c4fd0022071400282b51c410016101805b0352168c003806d038a1c4400880430a1a135c0c4819109fa021c0bd82b9052e1d3c201891f1016038c00241c5802213f40e484dd038a0ae480741c9856a00420e2c50d09fa3c1c01e805b0352135c1298833106223c447f84ce8023168c003806d0a1a016c0d484d700c613f40bd801103923c1c13b82b7061e13740e28447070109de27e81c91e0e00442d180070a1a016c0d484d702f6403c20882768393143400880370b46001c02d81a909ae13f40bd87110bca13ec20881c91dea4dcc089938a8823102c03642b7856e0ca213bcaa31f59072613b86de835313f44d241338e222582071c1bb0fe9016e28680e3007a016a071c2030b4613f40368f0701c614b400380870b0a13ec16385a3008613f4783850d000e021c00c817b00fe00ac087813309ee0422099c5a3000e01fc02184fd052e1374286806d0322018c04380191a2606a406c8ec90b521a440e440e3800e021c2f180091e11016e2d18007010e13f402d80090669016e07182770a5a137428685a3000e13f40bd90dd105a20d43ef880b1116120c06c8133008e10cc2fd84ed08223fa47f9805b1d9104ce286810909aa216a071c52d09ba01b428684fd1daa3da401e85e921ba20d440580e302260c4c7ad40e38a1a13f476a803d0b46001c036806302f6120c09c813301b213540718d131ec114b618e806c8a1b168c036806309fa335475642e985d23ab2285c6910531142604380191a4913f628585a3000e021c1b888810b46001c04380a4835306a417c44fb8872168a1e8ceb51d1e0a2475141d18ac21cac0d1821f10fa207443981cf03a248dc29d81150d610eae1d5820687970f24477437f89864c9416343358bde17a480742158a3630f2101c37f09f6085410183d107960cd458e44fb998e334413b8d5c886f0af421b44018ec61da420044f98f8632aa166c2cd1b0513de26a8a6285bf0b7c1bc44f3843e2af2267c74f0bd6252a20cc5e308311336363850311722314296408988520222260cd4f109512d6891885d1629118e3dd89b088930da46bb42198f020862215c5cd1a6609b2174c5c11d160a3c14682771c023a842318e9c82fb14fc0be82e8833b10a40ce43e78afe15dc8ef4383906e31321a5c5d307cd00961128382802f005c012402180420d2a20bc7cb096904fe0b4813e84ff192c13f430584da173412685c1060a099a1fbc41707ed0d6e115842a859711f41ad425184a20b2a213c4490cb10f9e2ed84268697004c1f3424f93860d2a008c01118d504265db8108806b093c01a41b7836e1d0498a44bb8dc21dd215ec2bd058d12d639b92f2894f4a2415ec2bd094310a452e449fa61602da01dc4f9001210a4083864d007600a2037c33b001100ee15c83bb00de0024376803a893b1b943914497892e1f0c3dc8bf6892f2e7c3da8ba2839307242d0867d160d1216883897884e33b441388e9a88ff4c3424292b1237d106633e845f169223f430088910fc622bc20c861b0a3a11fa138c2891d61015602a87e126f909ae442827104d50e760ef877c872b29ec04389ea86ff1eb434a435581aa0cd21a6c7d523d1052e04380190295065e1ba819683db13542668eaa834f08bc0438019117a4c8416b916681bb08bc043801903d207b48b38097034e010c06e41978332021c11781970032021444b827b8772469a01dc2bb094a453c01d89db13aa067c214808720f20ae49118807087a0de46128bfb14660d3201dc27b0ae610a421f810709c24eec01d427b8ed60d543278773033e192427b842904f50d56327864926221dcc0cf876b010e2bd41ce837884f71dcc3b58355033e021c1ce835704f50d5611e83ea859f49e436742b1962225aa10bd119128d0686952893882bf0e4c24b815f093a085c1aa83c503420e541588a6f230a021c4fe821d0942129c1a7836715921bdc25a8b950b2a032424f90531102366c08b87bb0caa251c855891306fe1cc445481fb059e2e6c42081611732151c20989f5164112d624e8355072a085c53784c1096a12ea260c49d06aa0e5424b815f042e29bc1589185094e0d9c56490531b36130458c84a1072642d449f8c3f16c62e6428e85471739130604389fd215234fc5ce44a7894e128410b849d06aa0e545378087092e057c1c984fa8977125c0af84a1072631142508692894f125c0af86ed093a0d541ca82b1230a129c3e58b20896b369c24b815f0dda1fbc24e8355072a0ac48c285230c7d129e24e8355072a0ac48c2849702be1bb43f7821714de148c90a8b9c894312741aa839509410d5610b849702be0e4c5348355230a129c1ba8886894f085c5348393092e057c1aa918506ea067c279435596d2085c534808713e6127c82982f50f86125c0af83930e1e002425a84a71592) (ReplayFast.packedGroup 6 0x17c0ef814506221bf44ea89b700d1017e1b4836705160a1c04a820104120ef40f0801924420ca402f81e9067a0bfc2bb857f0056019c230428b850e083c1008209077a0edc9108043009218141948e1d03d20cac1f384490afe144a143c1e10032002c05d80c1220624440f741e1817e0a2c14381e1094d0a1e214828719190a2e21483bd11310a1e1de908484ff07741ce420d86021e543c98152834f15c40d6823503cd0036001800c8237130449d41038eba0f4206ec4af095900761dc80dc801f004c00e800e81bb08bc0a6810304f6348c06e8085034e14241a7811b045e053413d8103010a021c00c889703de031405480711b4e065c4d59221041a09fc14582ef1ab62774625427f810e369c91080a9041a15ec0388b9f000603dc90a87fd124a1ec45a88ba11ac234a2106c0c500e249043d8800303fe045c5d08b9f01c218649b5811f1ed1046e043814d01ba15ec506814d045e26ac08d908b0009046e0438da7029a065c06e8593045e09ec0d392410f2a075c2bd843505f2432c5aa8da502350796114925882d7021c00c82eb055205aa0f1c271097e401a0dccb63127d05ae44b80e882970534081c54502d6459c11783b902960792077c7c70e66068206acc250009008e594827f07a615f4143829f19fe12843f3802314ce0eec06a8087000e328c11f81030f96151c10681e303722504077832306521bac37182a1806a0de214fc3d319fe12841dd80d5010e001c65184c505520aac3f382bd017a03341bc82b1124e0d2c21380350dd63872143c0d5010e001c65180af17aa01ec5eb8671010e2a0413f82f106ba239c28f8bd100f62ca461f819284ff0a1c13f8297974a2e5a143c08715020a1c2ee852921d22cd2143cb1b010e1c3c0578a7084ff2eb42ee8b3884fb1efc39d84f284ef277c570847b15d5080e10187ae84bf080c299409f8406027a129c20308a50886101859c8423080c249420d840612f2034c20300d10816101834283df080c24a41b9840606e2077c20301dd0406101810083c7080c20f41d3840624ba0e4c203098d071e10190a2838b080c22541238406048a0dac203083906a6101820c8343080c10240e9840603a20a9d2ff09364222000c20303aa329c0ec80008257159c1108c0d223e2822084c14d1ac5038e15682d70199036603b8a6e80db080c22b932480d7089c10d8ae880b7087410f8a6f010e27f200dc01b13ea298202cc203045e1dfa001c00300b2021c233888080b3001c02d8059222e042400180d902a60a6461f89a080b3016406c870f06c601b4003806b193d016600188810676001c02d80d90e1e0424393806b056a480c13e805880db001c035800300b60e4c0368881025646a456a406d87260424035800301b2016c248941b22ea0e7c0a9829901c601b461f839915ca05d62908a3e82a701ac003805882570e4c02d80d50922328c0af410980d6000c02d83ef110202be11f835480d7000c02d81531102021c003911502a6000c02d888101aa021c0038ca301b21c3c1bc84fd067202bc0af825f067e1c9c4e1833b235202e44a0806b240642d425082ab056a390c0848681151214945eb83db055d01ae02d80d90e1e054c0018881010e0de427e80d5000e328c19c80af02be1c9c03583bb04fa042671e82871e4102be1d181a080d7000c0a9805b1102035404380071946042406c870f06f213f412f89c3067625048d4833f0e4e01ac5a580af04fa3532035c1530006220402d80d500d642cc15f827f262d01ae10181530006016c44080d5010e001c651815f01b21c3c3ed810903520de427e825f13860cec4a080b9015246a439381b500d605d4291812b025a05240c981d28257080c1558339067e107c0958e1d006a1d0c2a085fb157207ba0a9c05b0bba0dc489a800301b22a5c1798d8681c72df417989f280db285c1798bf680070bec00187d70389000e0a9807b01c603645af81c705de01b4001852906ce2742001c0d9038e01b4177807b01c61e5402d86650e1e0de400192a10421071e03d80e316be1e5402d866501b21c3c03681c706f2000c95089ec8007000c84582de838f01b407180d90e1e0d9c3cc415380f600240e2406d80f6038c06c806d038e054c0018aad0421054e0e3806d00f6038c5af80d90e1e016c294821108aa27445818152838f071c036807b01c62d7c06c805b0a5208444e88009038a18743ca869721164a820e3c06d00f6038c06c80070006084495080090f2a0712036c07b01c6036438782ef038e00240e287950392001c001806c839301ec00481c50f2a038c06c870f00b628bc3cc92a10c3a422c34b41c785de01ec0718b5f01b21c3c02d852316ce28bc3cc8aad1606000c0a9c71b02a606620e2d0eb00b5038e03d805b0faa038a0d4c1a91745042639381b50212159c0d4c2f117ed042645a8b9c81b3016c06c8109142a0bcc1778bf51a022e82084c0d900b601ec5fa82f10bba2e8206cc05b01b201ec0d481c7021207142ee8727196a0bc42928bd6836b06d457541c5810e01ec0e2805a838f34f406c41c595120bc42ee8a6e8353021c0038ca500b5042606c8087000e016c334833b00b603549149223056a341c0af86a081b3036402d87cf01c719941da40d988d2220202dc0e301b201ec02d913514220b9459640e380b611a4071852900b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2274475872f021101ae0438a3f005203440438a3f00f62bac014870f241e4ae43ec8aef00e62b5a014caed01c2167c07c8079036228fc28f8ae50a4a2b8c035802912ce03bc37f834f00064ccc0a988e715ae0db43e984290dfe1c741218f4080531b9420680290bf903be1848dbc80d7038407c8aeb13be2bb40d88a3f0a3e2b9437f852515c6167c03c834f12ce000c03b806b15c202cc0648ad713521f4c08c933302a501ae0d88a3f00ee038407c8aeb08fa2bb428f8ae50dfe1494571859f00d6259c00192f91dc62b1c244849b01f62b9c56082cb0cde03bc57741b180f20dd457641198b82170c4bd407983622b5c03c8a3f01f22bac070800302322b1c1a983f110fa238c2cf806b0f822bb44b3851f0a4a2b9457186ff093a4d3c0a985a51b7a257c9e741538aaa156c0a9849b009a15aa0d8c46915d90466070859f00f228fc03580f915d62bb428f852515ca2b8c55690c524fe4be408c841309122b9c5708dbd15de156c39586551e4e1edc65d88dc80f32bb407c8aeb01c2167c0d88ad7040a2b9428b807883631fcc57640f981f206c45118a3e836306c40bd82ac836303e41b98aec81f303e45708aed05f6207a07cc07b13be0324070847915ae1f145768a79147e047457280f900e2145c32d8ae281f32bb406480e108f236b428b834f00f103861e78aed15d204f451f800315d644d456b83c30f8608941ae802510f221f443a8813107620044398d3d13be01dc059834526122b942aa81650306146c57185790ada2bbc0048ae70e56038407c8ac1018e310c0038e3303fe019c01b81a5192d03e685a83a10882095429c829b0a0a19e402040e180ee29e446981f515824a9c29e40b393be2bac3e1800315c209dc4a640798fda2b8a006c7bb07a602cc51f8087023a277c0048ae50dea01e4574914b1882238c0af800d26c22b0203cc003016628fc04389df04520f4c08e8ae50dea00241e187bb04760d7c9d0887510ee010448386530cae19545608ae101c242b407c940d00f22b8c0aa856d135606e207cd36102bd02ce38780d100e72bb41b087b50e8a07ec0d8822500064e8443e88a9100219cc4b38501068a2b840e389df04ee21040648a1901f22534047807326fa1fc405941fb86c21d144b3852115ca0d145708a4513be071e214920f047e0ff45a2810720f21e5400bc017128105460a881b18a422b920a8c7d9241e09041a289df15d6143c570411d95ae021c4ef815100e204745638aad0e164be42098ae103f617641a7835f15d6336c576415195ae054457683cf048d054656b835f0f7e021c4ef822900060f7c43e88a9087a104c21083cf15c22104575411d810e277c00c816f00e202141a881fb15c20d144cf92db08422ba457687a50a462b8c5d88698818b288c08e8aed010e05bc06290e303c20dac97c90d504ee0c640a840c595d60474576800300e21dc456380c506b22b0425a825710722a9a062c239018a2bac08e808713be000c0389135045626a4574411d86ee1632062c08713be01fc0428019018a03240e38ae10362108408e422b95da08e404389df00fe021403880190aaa206c574822b14462bac6d9880315c2108497c862d158e42a456080e118420b840e381b116c5091e575813d040b05bc04389df12de104c5748205133e2b82102c47d04521f0c00180c90caa21041fd8a91115621fc199926b069e1d4c5b68aee83f708a400180c903f625348b989dd0f061fec57688a5253e25ba0fdc45d01ca09dc23c81ef9b4e2ba2065ccf501962f8c28b8bf083d3420c1f541e1847205b42df41df92561fa459f41db860a00120e9c42d0d5635ba0d0c2fb19c905ae0f684d11d4904fe164857d1289003600683ca8213003427840a7801a029a06fc00d215503060069368817700344104081801a209a034c00d03f5019e00687ea80c30034412404f801a1e42020c00d11d900fe01f8c0b1df500fe020803d1d49002e00183bf009e0edc005803f055a018415f891d16c60c7c39b86a903a61bac18982470542136a030c04f0dc6002c1df82bf1a2a00fc156804f076e488400286db0dd61bb41bc8341006a3094230403f80160efc163800b077e0afc0f08019077e08bc0a691a70182225c00580670102013c910874500d2172c2e986330c5e0aac31a8add1a2a01842bf876903ae07bc0d0803f005608141f2870b00ce02ec130846c81770efc117814d234e013c0f08019027e0c4c381403f81be00fa030c3bf0b96078400c822f029a469c44b882300b2001403090af04d101a60f08019077e08bc0a691a70182225c005804f0db61bac2ef8069063e208c0f48ba7074a01642558263130501a60f08019009e1b6c37585df0802001201fc299007d019e371804e80bf0714003404f877a017c02781090559013e1de804f07f21934027c1e1076e013c1de82c700bf03040f0805f00120ef41fc405f877a01a419481df03b6075c033805f03c20edc0278081057e34bc0b580bb10521ce413f825e81770edc1de805f00ce077c0f0804f057e02ec00c8c5b03de09fe245800482d717342e98bc7060e23949f6816b06f1077e03381e1076e440c326804e80cf019c034c00b04fd019e1de85090559017e1de81e100320a1c145805f065602541de81df194e2754032897280bf0a2c1438095040208241de81e10032) (ReplayFast.packedGroup 6 0x2a1407d841b034648dc67881cf091e02b459d88a30271039609b800d00762a34540913514de0e6c0018c1501ca0ff40e8856d1509053e22e805b14de0f3c54480030d4a053a0a8c48d07ed053e32a8d8a826f04dc9868a80826f12dc1e78a89029e04dc32a8a7f068a28844dc414f896e288468583cf09b21a9209bc3cf1512423453789550006053c4e882291b1604da0a7c429017e25d463c413794422a2a092c34f0419040668589d081bf00ec5468397073629a4006815b090d033e9018a50807700ec376803b0d760f3c54480cf1516186406f836314de000c4299221001a016c13e878d09d2362c95c86a4807700ec06f80cf06c62a2c53783cf1512000c1dd91830aaa040412d8a870f16239c53f93e719161a0a080c03b230615541dd80df019e0d8c1e78a8914de1f0c0019221082e0eac0068a8514d2057c27c805310ea04b443290f9065103b614e915314a1037e1d883cf0006453c8ab8683004d033e254800b0dc6003406f803b019e0e4c5438a810aca0f3c54483b114de31044e88955020202da06fc03b1b460e3a067c7c7024a0c2a026c9550aaa258c24d804d019e103437784f4819f258c108931a811b000c04640138026024c00180270d22129415680cf05324c1414088a10cfe0664219930708e6454400240cf855a129404986910006009c009940d019e0334023883f237e0a0421985c117ea285423d8005179a4c1c92140cf855a34fca06801d001a0fbc2528003004e004c27784ed0ada467c1408beb02c228545d08bf90b22039c20d40138fda033c9848d3d0c4a1f44671813714421c8c8b68ce715662c0445d858900321bec12981fd03e2154c009844f04b1033e0e387ed01261c8c6738ab3117622849af907b086606640838ce705324f3c05b40a391ea19c2049c5f900060bec004833b085202fc15d907b235200ec0cf80b901da152421285870ab627da047c07108524c94235806d013202540048151086611bc047809301460a247db40a38866049c0018fb908323ed2049c0a9205e3e6481490250126117c001800d03be282c14d821d018e20f2047c42908d600240a8808f0866010c142828d019e028c7f940cf807a437462685b50bc217bc83b91bf20be139c1f69070814710a499281510866028c14680090132022c416888f019e3e7c7cd861f2149033e047803d085201b49928009106a202c0a7883111fe20b444790a704e60a14045892b024e17bc59f90bf001a113406788512709028e14680de811f010c214806d264a025c6a48095038a00240a8817d284e023c1d681e1047234dc40481e90619023e214932502a2025c6a48095008601b40e2800902fa028c047843308d611bc123832b10c620fc27381ef0a9a0cbc2ad8ebe848f10a49928151012e352404a804300da0714004817d01461034047843308d611bc04c942707761a441238271107e139c36e81ef0a9a30a4127850b0ab60e547fd42478e260a343fc8eac82fb07c483d82710e460cac1d6869105d20eec0be424389aa023a0a8c42900da4c941208d49012a025c0e281508483000c9d9822b851a3f7a112c42900120dfa0a8c00309fe0542106c363184606aa051c97d0fd9027e4db802b014642b2044c42900320174044809f049502c605886670cd60ffa074c22905ea0832051c0a301d1088625b81f1129d08462b58a5e841b1ee41ee8d1e840b216401589b7085e145423a41ff876634220fdcc25183211ca0f7c429261a503460341e580063f3a0e3c003004d06e605982c68287088416240e18332067c6b180430e05009e070900102860c4c0134143943a3ea40a180e120024ddc6e2414383723aa478081131b8a038480084b709ce3fe450e8433000e3f9c0bd86c71932233a070c1b91d523c0426b80e11fb2216c1c1888c81c3009c78085f303723aa401e81c71f520c3c7e481431c5a24640038ffd02f606443888e3112c203848908ff904ca3fea0e3cf0103723aa408981c7217a20cc62641c783723aa478084d7218e233c1c58e2c83732874031802682873ff41478f00813f027c0a141b18fa208420bac941196503f64c9884301fe29141ed845101f9054e0018cc282a34ed47d9411d827e42ca08cca6f151227446048a7e8213000c5378a8d155e2a1207dca6f151a233454240f9885210fa077c56d0419038626b84830ea209ba06fc0031ff903465fb847d17e502e6004807b0852483c95c823f0f2a1e5c21e843f07fa17e42a48f6b0d4e172c2eb8429020e2d1402580b9086209d467640b3809602ca062c009098502ce061800908e1029678593b51fc5023e0018ea080f3095c49d878d066d01ce22c90eb04d20012035c6190dee037a034d107087e10f42068ca8805301dc10d887910fa204c400806919063612006c02900d62b940ba800d00d62b94014851d03dd00360358ae500522bac290851d0a3228fc5748ae30b562bbc8588ad7281a15542b6800d0e562b9a035c02900d62ba4039811d0a5228fa039c073147e031411c8371223901ce01480d100d701ac0398a3f02de03141b891c280e701ac0a8802880d701cc03580a480e7000c56b806b023a269c01487bf147e0d841ef887b121e21f445489df068a2b84064850112ca25a4575827701661954344923d148a21040f2861f0c261854209937d011e2ab44498891158e)) (q (ReplayFast.packedGroup 6 0x21fc1e187450fb60074006839b004e50342aa92db17a21bd438b804f05c61a1a027c6770e8e013a032c3e304ce01940fd40f183da05ac7ee40ed86be2f62037c06f255d03a623e802681cb10e403f818b030a29640e4814281830c6c06082c681c334e4044c089001100b6016936a812717bc6dd4089812603e2022c0450111037e38086e906d24d32067c3670f55031600e8b9c81872c5c14a82891c290306000804901860c6c062400182b605140ee819f03aa07640608001036a10f2060c14d1485003e0438019001d01b60a6819680b710a403640258436016a010c7c30049007e00f8020815b000c60240a7809611fa02ac3f300a902462f3834680d719ec05340698776105202ec59f052100b60b6802c80a709342e6826d0ba61ab45e9404da4060634976403b86621c2438283a6806f08bc1dc814d04f6038200dc3cf1512014c54380030076013498d801b14de2a34006839b21fe1d5460a8877120e21f440e8875283227443da895500ba2a0c0348a690e5a0c9c5d48c311e8a1d6433b803722021be4060406980a6000c543803b009a4c6c00d8a6f151a00341cd8955079e2a24a0c89d121fe1d5402e93e71506305443a912310f2217c034838914b606ac43486f903f209541924069885241e202ec42901ae48bc0b9817702e901360298a87079e01340358754809b00ec546801b14de01a4026839714d20a9c528805d00a608b454383cf1512505c1ad810080d7014c1e784990d0501a602e801b14de014c54383cf1512000c62090ff13a212643aa405d809a0a7400d8a6f0786014c54383cf151200ec54687b5000615544b185631502017422e865508ee190491f8981246a1ca424d8a6915060e5c90f887d10ea22a44328041070e141c0fa846480bb00ec5468053150e158c540855500d202a402e406980762a34034874b0ea6014c5438963035a15540f58003003629bc0298a87243e21d4432887d1002013414e803b151a0f3c54489d10d06024417681f500d62942034ca7f009a006c5378053150e00ec54683cf151201a44e880ad072e037c53480a9054e0df452840ad80a60f3c53f80690d06274401d8a8712c602b40548053150e00ec54685631502155402e40ad803629bc0298a8700762a341e78a890006487c1768a5110ea219446f8789009a0a743da8c6d03ea01ae1c383a914d101a60298a8700762a342b18a8112c606b42aa8955085201a2026c053150e00ec5468955009a033c118806b0aaa258c2b181ad1502079c0ac8631015901ae067823100d60134029801b14de2a1c1e78a890006255c93b8a7e819f01ac029801b045a29bc543803b151a0f3c544800313a21a0c0678c411a22255c1cb865714fe29a496a8a50819f014c1e789d100d6013400d8a6f150e2a2401d8a8d0006037c90f8c5305da033c53f40df80762a340298a870ac62a042aa839313e101ae02983cf000601ac60b802680d701340ce806a815b10a4082406b8c7201340358393058901ae02983cf13a200ec5468a89003629bc5438003243e0bb4067405d877227c2026c01b14de014c1e78a8900762a343da80a9009a02fc4e8868300ba01ac62e80ce80d702a4026803b151a0f3c54480bf00ba27440298a870ea62414067405d93a2006c0298a8700762a341e78a89000629fc08c8b590ea632f2026c0a900a6006c1168a6f150e00ec54683cf1512000c0268a7f182e19544ab886116b6158c4e880df150101360548053150e0f3c544920314a20df405f89d08037014c54383cf151200ec54687b5003608f4026800d00ba3034470890f0bba11a45288991151501760298a87079e0c0c3aa404d83fe006e0298a8700762a341e78a8913a21a0c00d839f14a20d6c606914b001a158c8f9804d1501006e1d68053079e1a0c543803b151a29a400d800d1a56103c095829d0585006e01d8a8d0e5a0f141d68053150e27441e7868315121ed400191f31516051c29183651502296c0ad884900d614745288655150629fc210801a809b01349f3405380a60d3c1f7800300762a3409b800d14de305443b890710ea448c1cd805d13a202b4029834f079e2a243da820d0d7603a43ac8a850e5a03b202ec053069e4f8c69e805c815b0d242aa881b00bb0d8c029c137001a00ec546805d0e1e34f44e880e500a62a142b080ac80a701740298a810ada4c22056c00300762a345378c1510ee241c43e881d07360f3c54487b5150a03ec084872b0836073c89b80ad12c1014e001803b151a04dc00680e514de305443e881d073615a40298a8501f6042426581ce81db03b4534405380762a3409b800d0ad2000c0728a6f182a21d4891839b00ba34f44e883cf15121ed40768a690e5a014c26b8d9081db0f3c54483a31a0a2aac07640e5a186017689a8137001a00ec02e84b7151a2a2c3628569000629bc60a839b10ea364408491230e5a29a41d189b9036e2aac1a2829d14a20b4453f405d951604dc006803b151a0f3c544895500062a0489a8a6f182a21f443980e5029e29fc1a281390b4e16a43cb81fd0402017485684730882108c91c8a85090a103430c800300762a345378c1510fa21cc2209239150a2a2c54186f5079e255413e86bb01fa03c209cc137001a2a0489a80e5029e29fc1a28a8313a2000c01d8a8d14de305443e8873103a0e6c02d85550ada) (q (ReplayFast.packedGroup 6 0x3ee0788bfd00e2338c0928ba080bb03c4004801b068a2e54044852717422d440b180a3044606ac04c8003000e01745cf81170046300c3fe8413102610ec2e38d85097203ec4508131034e0032092c0f1003a003401280a31b4e0d145cf8803172903c65ce80f1038d04561ba87ec81e30f3c0ab40d9973e125c3dd80171741034e09286e906c502c605890ac81a3368c25d405782d2015a065cacf01a502b617280ac815f05340a140a78112102a04fc04b044101e6172807880a71714029409ba6d64afa043c0d1010d026606c80a2812b029c04d408d89be261a045c4b109ca0ca203ec007087901ce041843a80c3018405782f101f1018617782f31765016e01882be80ab0f24063806080a306a404f4033801600c404482bf0132054c37684b9087d00c61dc8003006200cc18e8f0a80670c6c0188e8b00b6381c15a8139006605f477d8283061e3bd2019cf07000a02540ed832d067216f477a40318062016c18d82b5027200cc028817d0b360b6404a8c4d105a043400281db065a0ce403940518636016c018803314d64ed404e40339a2602749da84d505b100c602d831b056a0e4c00180cb013605f4025808b044200c418e808917da00340198e2f1c66380401e8050806702240198bed018601f4028d0dd105a223c028874d0ac23e549d38ff680a3437441888ff21ce1afc7c8403181123c247828e071dda3a2c77f8eef049200c41fa800d0012070c0e080551e1617ac3a6898f0c8614d447d90a7111e014415282a3167e1174627865d109e21ac046825d070901560188eed0492139c0028f07059a3c0c77e81150a060152065c08901e200fc065818d1e12381c7768efb1d1618840bf800d18d2215c2b382b30809063604e80f12769032e0788fdd276a3c1200cc01905ad01ee03d80ca831701ec0dc418580f64bc20bec07b0a85039600c80e480bb006402e40c180f60302046c07b011905de00c8204813f006404f40b1803202c2059c07b016505d603d874882e701ec352405980320162071c01901c505c603d832e82d700640f9416180f626520acc07b09d5055e03d837a822f01ec08b415380f64c920a7c01914c9051e00c845a805f01ec017414580f60a620a1c0190e05026e03d809a827301ec969413780f64c12085c019112d00ae00c802a820f01ec4fc410580f6279207ec07b145503e603d8a2881ef01ec50240d780f62852069c07b147102fe03d89e0817b01ec51b40af80f62802051c07b13f9021e03d8a168033006403dc429020e02fc21482db01124d84057807b02be03da03dc3bb094a0c740698087094a02bc05e837900f6022421480c30b3601f42ad80a30e9a03f2069c33b056a10a403d858b000a03e427082cd087902f62528369000a422c08240af8852445c16d407ba57244d41fe84a5010e34f4214807b06f20c3c11f843d015e10fc27090c5017902be21480af087902f605e810a815f0cec25280871a7a10a403d8379061e08fc21f907b015e17041498b4502ad02f610780d701a646e40e5407b817a01ec09b83e101ef10a408c80f703c904de2528d3d0852021c1bc82fd241e1e4c8d4838c826b05fc00d40bd8852041c05e8089026a057c10941358852041c11f907923522d141e68279071904be0098152825722b455d8215185904660018e26822323744e5410986ba475a082c429087903de14a8c548143000c77c4097812e0284160405180a204443ee408386ea03dc0418198812717cc049410186ea1c8c27685fb190e1c8c41f819881fb49fc42a9339099103ee37f81d28187030c72840f791421c8a076c40704162af2074c0892511032e114821f13c102e632a911b247902b611180ac816f022416040ad818e0e4203ec07d13ed01ce64482dc80db000c0744069869e00da02ec7d50cbd008e23d9172802f02241194009802e017401180170006001c00d8c5900121f4486180b91a7a2e5c506835d1c4a071c510800d06d22d5c039816317ae008423d80291786031c1f18b288013006c0038023002e01a45cb835d00da000c05b8bd5172e43ec43e880110f2204c712822706d22d5c0b18183025a2b145068009015a03dc2aa80a90a6100260048749103e265205bc58b014638ba036c00317aa43ec43c88131c4a006c113870f0e8a002c00686e306d238d45ab8e070be6100c0b18921030620dc09790dc80d3005c5d287d300d204d4004807280d31d240e34023802e01a400d8077141a0a5c00b8069003601dc5068d3d00f62f5c0118071004221ec487806d00221bcc0c99079133e02da036c069003601dc50680230592005c69e8071184a41e424f4069802e017609e80170fe62e5c5ea806917b601b43e7805d038d01b60438a0d17ae5064036800c80d3005c043837500d1005e1e7801680bb01ec8b18994802f071c00b8bd500ba1d2200bc017242a005c5ec801b17ae14845e880cb068a2f0a065c50f241e283200bc1c701961e5c3ca8bd901f61f643e580ed000e006c2908bd117ae26741a28bc30a1e28341fe833b047e41e45a280bf002d03ee3a48193010e14ac00d842102e1032e3ea88530faa01ec0e389950f2a032a076c795172e03b40438a0d17ae318c5228bc301f62f6c3e580cba5b6032a07dcbd7172e03b40438a0d18c629145e1879517b21efc001822907be21ec4878879124a) (ReplayFast.packedGroup 6 0x4241ae804500120f0c599800d164e0e6c1a28119038e2cac01881651bfe039c014401d8096011400a81050452000c00e801b004201dc43e880100462c9c1a28a21165614845984045809604140368b2c8077013c076403380ea020402a8b0d00f100ae1af8aa6803f01a41b1401780824cf2004c0891a7e226c02287630af20024910800d002e0eec2aa878f0e8a006c89a801f0a4e00ac01d90bb006601ba015c0150056035c00d835716ba058c05589b9068a2f3200fc00d0262000c00f4045913615e400480032442003400b83bb0aaa1e3c1038d3f003604c48ab801f802a057c293802b01ae175400f403f80820224001899b00c603d40098a6b007e4ed4115403f807e3a2c6678f071e163bec0c092f715e6393404685bb0b721a6c444874d01220f04464806b022214ba020c041009a4ed4022405186420392026c04109a601340288f1e809b013419080e5000d00be0b080870ad200ba030c3cf00c101ee1e7807a805f0f3c0174087879e36f2040c3cf020d01e61e780f680eb0f3c05f4055879e02f2025c3cf165d00ae1e78bf48017344c000c3cf002602240318027000200c40a280b314424c3400e800b02e600ac0258075209a1d3c808404b879e02645fa402b879e02640654001810201e40408013009602240318001006202cc015832900aa10342ba8237216a03541284055879e0ca4013804b219605d402a8c9d011604a40b5405582061d3c0f1402b806202cc0eb80890002012c04a915714424c341a285932482007425180dd0f2e31c402a802a81030f3c0138013006202cc005808714424c341a2801d025501e60098089006209aa03ac0890cfa018e03380751c66018c093407580e2030a02ecf0900ba0a3c719406781860176003805d02f63abc0938f091fc213542fa8faf1a5a0c4c809405d879e403c0bd8eaf0866009c784803d066a0a347e0808300ba404c26b8711000a258448c900500ca36a40ac84e1281901768078f091fd60a347e0802700ce01748028c290a060f3c03a80fd0c3203e203ac3cf00ea346461a407588fa186461b4067a81a344c69c405d8bf6139c45d4039807200f472b40558f920de2028d3b300810126306924280030004024831b030901361218040808b000c77b40418026000c7d94025879e04da00fc7c3136500560338ba100822e6405680f100aa006c00a856d281900560208b9900ce2e8437a80f100aa006c6d38b9f0146000c012801516a22e3402681671632047c32b811a802b03c402a801b004a48543cb823b02da005402289aa802b48543cb801f0476053c0ca801501b60142012c05d17462e6c39580f100aa006c00e81af1b4e2e7c0338ba10c32125c006802500822e644c580a300062e5408b80c91006195405c846300ea110c2228913121621cc4548907270a119431d815080cf015400d813d01e1017602a805d00350156020817b00aa03fc078804101022e6202ac00d014601545ca80c900822e640b28077044605ec001800718b201e471280b10ffa1fec054881300ce37fc6c28031037e0462058c0a300ee05ec0018055172a088c0208023173e068407f40a984461ff43fd881300ce06f46c2407982f601045cc80f101a601e202ac041173203c42908ba10fa24c24322820100aa199c28d80090ada02c45b19109016d015607880a300822e642908ba11442003498481650446286c22080b5001202a42b68ba31736068c91c88d500aa2c6406f804c816b010452b40ad8a320022054c0890af20342040d34900f3146c0044041808203c40518003068a2ab45ca8413015a2e8403c801b1b4e2e7c08b8217108101e60408009015a01e2040c04101e243142448aad08260d145ca80a9001a028c0778c0117362e8c9c288d1114e210404040ad808203c405680df001102b602080f106de006c054800d004a05e4385813115fe20141b48b6905ee02d46fd8ba2815303c451080f10b3e031400d8ba101324c3407840998a4e0022040c3cf173d01e62938ba080bb34fc078404196a203c4051804101de2e6c02e801b013206ac111816301f603640548079163202043fe87fb10be02b44328ba317360034092829d054e49e45b440ada69243d43af8ba10f2e0824a07932a8103017400d81ab01462d440b180f1008203bc04c8223173601e458c80f10146000c0268b9500460d345cf4079878e031c986800d0346020405d884d10be01e2054cb5100ba006c0b181ab014602a40798b19015a1ff43fd885f224601e2079c0f1008203bc02e80990146006c11180a901e61fec5a881ab01f603640b18b9b078e04b45ca80c900ce068c0d2800d16d208d42bd83a4825b0d1407840f38146000c07980c9009a2e52092c1a316a20f1c05188cb00ce48e4064844112062e5206cc1630146088c07880ef078e000c0968183101e204440a912310ba20643ff80791632036405480f302b607d400681af039903ee0788c01008103660518223025a060c40788cb01e203bc5cd8ba302b605740a4800d035e0bac0d18d69270a48e40338b690912110406481b302ee2e5202ec0f1008204f45d0815507b201c4092404180ba03ec1ba805d01f602241a7816f01e208ec5a883c700062e8437b8da7068a04945cf80d9172a045c0388619128e19541ec819b121a2424020831b124a1ca410c81f71ac1)))) (q (q (ReplayFast.packedGroup 5 0x2c00d8225002a02cc21f401b801600c400ac089086e03841d180150096009c0148711004900460258043007600a49e88032801704bc11d859f01120d9c00580310316275c002400b86ce02241608437014e03841d1831b002a012c008817b00de422c2458047087a0064091800b00350056160829d002a013c1778022803700ec00e84cd003501c616488d880930b24024400b80160482004c11d001100b6164802c80df0b2404d406d80162b0a035c13f001100d601a800880d312cc00440618016120202ec2c926d5016e345800880b325dc0044055a6c20022027c00b197101364a980088097002c783404785520022022c00b1df5010e0058e8a807b002c782403b80163bd201cc00b1df100ce0058e068057002c77b402980163c2a00ec00b1df9006e0058f02802714dc00a400d8142002e044801b0006018c2f780290026030400682c705ba00ac01e811321ba20d4405888b0016027426a8e610bfd002e059800b0376027c09d400d8182018c2f7834f00260e4c018831d07720eb41ea82c1002a437414e801d105a20cc43a810d11e2219401480130b360b7434f800d0056324426b82ce8057004c1694029806600a40158003000100ce189801a805710dc009830f019900a600d8013000a44ac21d401b8026033200bc0890181004e00d801300e2090400b401b800a000c00d402381120d3c95780e90065006e00d8089058e0e4c12a8007031e0d3c0118015002601c407080e9014e29ac01580a50e221022011c467000d004e01183ad000e00a4002809b06ce004a014c0050036001c04480470046071c219930704aa01fc316839302f601c416082a905aa0aac085801900b200ec01480170322063c1018123028e0c7404980430512017401c8419116239c201cc0391fee3fc40998ea68087005401580eb00c2140c0c3403b8106001a015c29b21ae0072014c34f02e208ec122402381120b1c00dc01b00e2005c003807f000a023c010c00703120224021805900b60d9c245401d87ae49c403d401b800e01fc1468273050a3da41a7804300364dac136866d152602bc047401b800e05b41a78007075e023a004c0450012430c598801d2162006a00ec04b020a14842878b2b068a2c9a004c01d00960114004801500062ccc0068c1510f220ec0108071000e01fc002825504ce00ac1b78b308043000c00a804500122ccc00e800d182a21ec487887d115221fc044806300961f0c08282290786008400d8023164e0d140e3813d165619f4598835f0dea00ea011c47b128e2104598841300e50086001801d009600540828229004201dc43e88010046041403b80150006) (ReplayFast.packedGroup 3 0x33400284c3062a00b2007c00b00e2002c003834f001b001404480cd00fe0214016803f0092017418b84c3019d002e003800b069e0ab2005c00b000e0d3c044805b0282033402f80970031002e003834f055a000c0058007003e0224031834f033201fc01f804b0086015438a85e3000a014c00684c300720c8c00c8af902520182006c3bb062e1bc401d85fb02260fa4022400b800e007c1a780891bbe19fc042803f00aa351c36e86ed002600240358069001a0ad4023803500b20c5c47b805709c601b2003c0030056005c0058043000e002c09a8032801704bc005814d045e0224007814b000a0084944400b825e)) (q (ReplayFast.packedGroup 2 0x1c00580090559002e4be831d061e000c0084009800e002c391800900a20332004c0070112000c033800b006e1c8c6738b01033219fc020807f010a00140258043085606c42f181150dce0034004804d006a043c1f480450202071c01e8065005d002e1ba8007801601c4007800b000e0d3c044814101c6) (q (ReplayFast.packedGroup 1 0xe0008365000a422c1b8807c800300241568001000e25f41b48abe8003001c00180010636250a001c00b0003001c04482c70006000437484b88017) (ReplayFast.packedGroup 0 0xc00084670559)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32458 : (runProg 6 (evenMask 217) (s32458,get4 s32458 0) p32458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h82 h86 h88 h90 h100 h102 h104 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R (R Z7551 u88 88) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z4853,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6734 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z178,Z3620,Z178,Z178⟩,⟨(R u20 Z979 20),(R (R Z5022 u38 38) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6062,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2875,Z6988,Z2875,Z2875⟩⟩,⟨⟨Z390,Z3814,Z390,Z390⟩,⟨(R u90 Z1265 90),Z5181,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,(R (R Z6223 u82 82) u116 116),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4490,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1464,(R (R Z5679 u38 38) u102 102),Z1464,Z1464⟩,⟨(R Z2395 u102 102),Z6454,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3232 63),Z7376,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3460,(R Z7649 u116 116),(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4885,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1796 100),Z5844,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2707 49),(R Z6786 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3668,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),Z5041,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2115,Z6122,Z2115,Z2115⟩,⟨(R u49 Z2926 49),(R Z7083 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3849,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1333 90),Z5461,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2252 44),Z6272,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3120 u108 108),(R (R Z7241 u82 82) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4597 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1530,(R (R Z5723 u38 38) u102 102),Z1530,Z1530⟩,⟨(R u44 Z2465 44),(R Z6558 u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3255 127),(R Z7489 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R Z7714 u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z794 79),Z4913,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6836 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z290 86),Z3706,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5093 u38 38) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2141,Z6163,Z2141,Z2141⟩,⟨Z2971,(R (R Z7155 u104 104) u116 116),Z2971,Z2971⟩⟩,⟨⟨(R u90 Z488 90),Z3978,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1376,Z5497,Z1376,Z1376⟩,⟨Z2327,(R Z6354 u88 88),Z2327,Z2327⟩,⟨(R u127 Z3166 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z678,Z4686,Z678,Z678⟩,⟨Z1553,Z5752,Z1553,Z1553⟩,⟨(R u113 Z2525 113),Z6595,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z7510 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R Z7795 u116 116),(R u65 Z117 65)⟩,⟨Z961,Z4987,Z961,Z961⟩,⟨Z1980,Z6000,Z1980,Z1980⟩,⟨(R u127 Z2837 127),(R Z6905 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3761,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1181,(R (R Z5157 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2167,(R Z6194 u82 82),Z2167,Z2167⟩,⟨Z3003,(R Z7180 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,⟨Z1413,Z5636,Z1413,Z1413⟩,⟨Z2358,(R (R Z6392 u88 88) u116 116),Z2358,Z2358⟩,⟨Z3208,(R Z7310 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z716,Z4765,Z716,Z716⟩,⟨Z1644,(R (R Z5804 u38 38) u102 102),Z1644,Z1644⟩,⟨Z2541,(R Z6663 u116 116),Z2541,Z2541⟩,⟨Z3319,(R Z7529 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R (R Z7561 u88 88) u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4858,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),Z5828,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6752 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3637,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z983 20),(R (R Z5026 u38 38) u102 102),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z2883,(R Z7037 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3826,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1277,Z5189,Z1277,Z1277⟩,⟨Z2229,(R Z6228 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z599,Z4510,Z599,Z599⟩,⟨Z1494,Z5694,Z1494,Z1494⟩,⟨(R Z2399 u102 102),(R Z6484 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3238 63),(R Z7395 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R Z7664 u116 116),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z4891,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1800 100),Z5848,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2732 113),(R Z6796 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3686,Z247,Z247⟩,⟨(R u86 Z1052 86),Z5046,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,Z6135,Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3864,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5474 u38 38) u102 102),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 Z2261 44),(R Z6284 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3124,(R Z7251 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4606 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1534 86),Z5734,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6564,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3259 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R Z7727 u116 116),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4918,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),Z5871,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2788 86),(R Z6865 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3729,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1129,Z5120,Z1129,Z1129⟩,⟨Z2145,(R Z6172 u82 82),Z2145,Z2145⟩,⟨(R Z2987 u26 26),Z7162,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4014 u38 38) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1390,Z5587,Z1390,Z1390⟩,⟨Z2340,(R Z6362 u88 88),Z2340,Z2340⟩,⟨Z3184,(R Z7282 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z690,Z4721,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5792 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6608,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R (R Z7827 u104 104) u116 116),(R u65 Z128 65)⟩,⟨(R Z965 u84 84),(R (R Z4993 u38 38) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2019,Z6016,Z2019,Z2019⟩,⟨(R u127 Z2847 127),(R Z6929 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z364,Z3765,Z364,Z364⟩,⟨Z1190,(R (R Z5161 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2171,(R Z6202 u82 82),Z2171,Z2171⟩,⟨(R u90 Z3007 90),(R Z7186 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4155 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1424 90),(R (R Z5654 u38 38) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2367,(R Z6399 u88 88),Z2367,Z2367⟩,⟨Z3215,(R (R Z7317 u88 88) u116 116),Z3215,Z3215⟩⟩,⟨⟨Z720,Z4807,Z720,Z720⟩,⟨(R Z1654 u88 88),(R (R Z5808 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2545 49),Z6672,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R (R Z7536 u88 88) u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R (R Z7565 u88 88) u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R (R Z4872 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u102 102),Z5836,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2645 u116 116),(R Z6760 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3644,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z987 20),Z5032,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2104,(R Z6102 u82 82),Z2104,Z2104⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7043 u82 82),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),Z5443,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2238 u108 108),Z6236,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3085 44),(R Z7227 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z608,Z4530,Z608,Z608⟩,⟨Z1499,Z5706,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6500,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7403 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z7671 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4899,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3691,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1065,Z5051,Z1065,Z1065⟩,⟨Z2133,Z6147,Z2133,Z2133⟩,⟨(R u113 Z2953 113),(R Z7094 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨Z1355,(R (R Z5479 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2295,Z6310,Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R (R Z7262 u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4634,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1539 90),Z5739,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2509 49),Z6572,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R Z7501 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,(R Z7752 u104 104),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4957 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,Z5955,Z1912,Z1912⟩,⟨(R Z2800 u102 102),(R Z6881 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3738,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1153,Z5134,Z1153,Z1153⟩,⟨(R u44 Z2149 44),(R (R Z6178 u82 82) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2991 u26 26),(R Z7171 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),Z4074,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u20 Z1399 20),(R (R Z5599 u38 38) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2345,(R Z6372 u88 88),Z2345,Z2345⟩,⟨Z3196,(R (R Z7291 u82 82) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z695,(R (R Z4742 u38 38) u102 102),Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5796 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6624,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3296 127),(R Z7520 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z141,Z3604,(R Z7840 u116 116),Z141⟩,⟨(R u20 Z971 20),Z5005,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2027 u104 104),Z6027,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,(R Z6950 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z372,Z3774,Z372,Z372⟩,⟨(R u20 Z1200 20),Z5170,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2181,(R Z6210 u82 82),Z2181,Z2181⟩,⟨Z3012,(R (R Z7195 u82 82) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z550 79),Z4422,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1432 90),Z5660,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2378,Z6412,Z2378,Z2378⟩,⟨Z3222,Z7324,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z728 15),Z4838,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5812 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6696,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3373,(R Z7540 u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7636 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z4877,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),Z5840,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u20 Z2665 20),(R Z6765 u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3661,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z991 20),Z5037,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2109,(R Z6114 u88 88),Z2109,Z2109⟩,⟨Z2912,(R Z7051 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),(R (R Z5455 u38 38) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2245 44),Z6256,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3101,(R Z7234 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R Z615 u108 108),Z4546,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1510,(R (R Z5719 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6547,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7431 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3508,(R Z7685 u116 116),(R u1 Z41 1)⟩,⟨(R u79 Z790 79),Z4903,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5859,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2753,(R Z6822 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u86 Z276 86),Z3699,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1112 86),Z5055,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2137 44),(R Z6158 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2961,Z7133,Z2961,Z2961⟩⟩,⟨⟨(R Z483 u26 26),Z3881,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1369,Z5492,Z1369,Z1369⟩,⟨Z2316,Z6336,Z2316,Z2316⟩,⟨(R u127 Z3154 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,Z4658,Z669,Z669⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5748,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2515 49),Z6587,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),(R (R Z7505 u88 88) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3560,(R Z7766 u116 116),(R u1 Z101 1)⟩,⟨(R u20 Z925 20),Z4980,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1922 u102 102),(R Z5973 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2821 63),(R Z6894 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3747,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),Z5141,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2153,(R Z6184 u82 82),Z2153,Z2153⟩,⟨Z2997,(R Z7176 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,⟨(R u20 Z1403 20),(R (R Z5621 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2351,(R Z6380 u88 88),Z2351,Z2351⟩,⟨Z3200,Z7299,Z3200,Z3200⟩⟩,⟨⟨Z708,Z4750,Z708,Z708⟩,⟨Z1628,(R (R Z5800 u38 38) u102 102),Z1628,Z1628⟩,⟨(R u113 Z2537 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),(R (R Z7524 u88 88) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3616,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z975 20),Z5009,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2039,(R Z6034 u82 82),Z2039,Z2039⟩,⟨Z2865,(R Z6957 u88 88),Z2865,Z2865⟩⟩,⟨⟨Z377,Z3799,Z377,Z377⟩,⟨(R Z1259 u26 26),Z5176,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2185 u108 108),(R Z6219 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4454,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1445 u84 84),(R (R Z5674 u38 38) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2386,Z6436,Z2386,Z2386⟩,⟨Z3226,Z7371,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z735 15),Z4846,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5816 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6707 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,(R (R Z7546 u88 88) u104 104),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,(R (R Z7554 u88 88) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),Z4855,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5825,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R Z6741 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3632,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z980 20),(R (R Z5023 u38 38) u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6067,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2876,(R Z7018 u104 104),Z2876,Z2876⟩⟩,⟨⟨(R Z400 u88 88),Z3816,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1267 90),Z5183,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2191 44),(R (R Z6224 u82 82) u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3056 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z586,Z4498,Z586,Z586⟩,⟨Z1465,Z5685,Z1465,Z1465⟩,⟨(R Z2396 u102 102),Z6456,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3234 63),(R (R Z7380 u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3462,Z7651,(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z4886,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1797 100),Z5845,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),(R Z6793 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3670,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),Z5043,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2116,Z6128,Z2116,Z2116⟩,⟨(R u49 Z2930 49),(R Z7084 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5462,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2254 44),Z6280,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7244 u82 82),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4598 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5724 u38 38) u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u44 Z2471 44),(R Z6559 u116 116),(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨(R u127 Z3256 127),(R Z7490 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,(R (R Z7715 u104 104) u116 116),(R u65 Z62 65)⟩,⟨Z810,Z4914,Z810,Z810⟩,⟨Z1885,Z5868,Z1885,Z1885⟩,⟨(R (R Z2778 u22 22) u38 38),Z6837,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z295 u102 102),Z3725,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5095,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2142,Z6166,Z2142,Z2142⟩,⟨Z2976,(R Z7157 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z489,Z3998,Z489,Z489⟩,⟨Z1382,Z5503,Z1382,Z1382⟩,⟨Z2331,(R Z6358 u88 88),Z2331,Z2331⟩,⟨Z3175,(R (R Z7277 u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z684,Z4704,Z684,Z684⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5789 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6599,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z7511 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R Z7799 u104 104),(R u65 Z118 65)⟩,⟨Z962,Z4989,Z962,Z962⟩,⟨Z2001,Z6007,Z2001,Z2001⟩,⟨(R u127 Z2840 127),(R (R Z6914 u82 82) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z3762,Z349,Z349⟩,⟨(R u20 Z1187 20),(R (R Z5158 u38 38) u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2168,(R Z6195 u82 82),Z2168,Z2168⟩,⟨(R u90 Z3004 90),(R (R Z7181 u82 82) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4146,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1414 20),Z5637,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2360,(R Z6395 u88 88),Z2360,Z2360⟩,⟨Z3209,(R Z7312 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z717,Z4766,Z717,Z717⟩,⟨Z1645,(R (R Z5805 u38 38) u102 102),Z1645,Z1645⟩,⟨(R u49 Z2542 49),(R Z6664 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z7530 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R Z7562 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z749 79),(R (R Z4868 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1737 u38 38),Z5830,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2634 113),(R Z6753 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3639,Z194,Z194⟩,⟨(R u20 Z984 20),(R (R Z5027 u38 38) u102 102),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2089,(R Z6091 u116 116),Z2089,Z2089⟩,⟨Z2884,(R (R Z7039 u82 82) u88 88),Z2884,Z2884⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3827,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1280,Z5190,Z1280,Z1280⟩,⟨Z2230,(R Z6230 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z602,(R (R Z4517 u38 38) u102 102),Z602,Z602⟩,⟨Z1495,Z5700,Z1495,Z1495⟩,⟨(R Z2400 u102 102),Z6490,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3239 63),(R Z7396 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z7667 u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4892,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1801 100),Z5850,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2733 113),(R Z6798 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3688,Z249,Z249⟩,⟨(R u86 Z1053 86),Z5047,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2125,Z6136,Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R Z7091 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5475 u38 38) u102 102),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6288,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3127 63),(R Z7253 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4610 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1535 86),Z5735,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2503 u108 108),Z6566,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7497 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3539,Z7729,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4919,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),Z5872,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2792 86),(R (R Z6866 u104 104) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3733,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1130,Z5125,Z1130,Z1130⟩,⟨Z2146,(R Z6174 u82 82),Z2146,Z2146⟩,⟨(R Z2988 u26 26),(R Z7167 u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z496,Z4018,Z496,Z496⟩,⟨Z1392,(R (R Z5589 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2342,(R Z6363 u88 88),Z2342,Z2342⟩,⟨Z3185,(R (R Z7287 u82 82) u116 116),Z3185,Z3185⟩⟩,⟨⟨Z691,Z4722,Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5793 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6616,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R Z7516 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R Z7829 u104 104),(R u65 Z129 65)⟩,⟨(R Z966 u84 84),Z4997,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2022,(R Z6019 u116 116),Z2022,Z2022⟩,⟨(R u127 Z2849 127),(R Z6947 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z365,Z3767,Z365,Z365⟩,⟨Z1191,(R (R Z5162 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2172,(R Z6204 u82 82),Z2172,Z2172⟩,⟨(R u90 Z3009 90),(R Z7187 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4170,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1426,Z5656,Z1426,Z1426⟩,⟨(R Z2369 u38 38),(R Z6400 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3217,(R Z7318 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z721,Z4809,Z721,Z721⟩,⟨Z1655,(R (R Z5809 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2546 49),(R Z6691 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R Z7537 u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R Z7566 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R (R Z4873 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z5837,Z1765,Z1765⟩,⟨Z2652,(R (R Z6761 u82 82) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z213 1),Z3645,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z988 20),Z5034,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2105,(R Z6104 u82 82),Z2105,Z2105⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7047 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1318 90),(R (R Z5445 u38 38) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2240 u108 108),(R Z6238 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3087 44),(R Z7228 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z612,Z4532,Z612,Z612⟩,⟨Z1500,Z5707,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6524 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z7672 u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z4900,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1848 100),Z5855,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2744 113),(R Z6804 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3694,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1075,Z5052,Z1075,Z1075⟩,⟨Z2134,Z6148,Z2134,Z2134⟩,⟨(R u113 Z2955 113),(R Z7121 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3875,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1356,(R (R Z5480 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2300,Z6312,Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R Z7263 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4638,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1540 86),Z5740,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2510 49),(R Z6576 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R Z7502 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,Z7758,(R u1 Z91 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4960,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1918 u102 102),(R Z5962 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R Z6882 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3739,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1154,Z5135,Z1154,Z1154⟩,⟨(R u44 Z2150 44),(R (R Z6179 u82 82) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2992,(R Z7173 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z500,Z4078,Z500,Z500⟩,⟨Z1400,Z5601,Z1400,Z1400⟩,⟨Z2347,(R (R Z6374 u88 88) u104 104),Z2347,Z2347⟩,⟨Z3197,(R Z7292 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z697,Z4745,Z697,Z697⟩,⟨Z1606,(R (R Z5797 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6628,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),(R Z7521 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z152,Z3613,(R Z7841 u116 116),Z152⟩,⟨(R u20 Z972 20),Z5006,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2028 u104 104),Z6028,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,(R Z6951 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z374,Z3794,Z374,Z374⟩,⟨(R u20 Z1201 20),Z5172,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2182,(R Z6211 u82 82),Z2182,Z2182⟩,⟨Z3018,(R (R Z7199 u82 82) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),Z4426,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1433 90),Z5661,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2380,Z6415,Z2380,Z2380⟩,⟨Z3223,(R Z7340 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4840 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5813 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z6700,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,(R (R Z7543 u88 88) u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7639,(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4880,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1787 u36 36),Z5841,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),Z6767,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3663,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z995 20),Z5038,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2110,(R Z6116 u88 88),Z2110,Z2110⟩,⟨(R u49 Z2914 49),(R Z7052 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3845,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1326 90),Z5457,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2246 44),Z6260,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3110,(R (R Z7235 u82 82) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4593 u38 38) u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1516,(R (R Z5720 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7458 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,Z7693,(R u1 Z42 1)⟩,⟨(R u79 Z791 79),Z4909,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5860,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2764,(R Z6826 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u86 Z281 86),Z3701,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1122 86),Z5056,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u44 Z2138 44),(R Z6159 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2965,Z7136,Z2965,Z2965⟩⟩,⟨⟨(R Z484 u26 26),Z3885,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1370,Z5493,Z1370,Z1370⟩,⟨Z2318,(R Z6339 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R Z7271 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,Z4662,Z671,Z671⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5749,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2518 49),Z6588,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R Z7506 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,(R Z7767 u116 116),(R u1 Z104 1)⟩,⟨Z935,(R (R Z4982 u38 38) u102 102),Z935,Z935⟩,⟨Z1923,(R Z5974 u88 88),Z1923,Z1923⟩,⟨(R u63 Z2824 63),(R Z6898 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),Z5144,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2154,(R Z6186 u82 82),Z2154,Z2154⟩,⟨(R u90 Z2998 90),(R Z7177 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4106,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1404,(R (R Z5622 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2352,(R Z6388 u88 88),Z2352,Z2352⟩,⟨Z3201,(R Z7307 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z712,Z4756,Z712,Z712⟩,⟨Z1629,(R (R Z5801 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2538 113),(R Z6652 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3316,(R Z7525 u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z172,Z3617,Z172,Z172⟩,⟨(R u20 Z976 20),Z5010,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2040,(R Z6035 u82 82),Z2040,Z2040⟩,⟨Z2870,(R Z6975 u104 104),Z2870,Z2870⟩⟩,⟨⟨Z378,Z3810,Z378,Z378⟩,⟨(R Z1260 u26 26),Z5177,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2186 u108 108),(R Z6220 u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,Z4458,Z565,Z565⟩,⟨Z1447,(R (R Z5676 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2387,(R Z6440 u116 116),Z2387,Z2387⟩,⟨Z3227,Z7373,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z741 15),Z4847,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5817,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6708 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,(R (R Z7548 u88 88) u104 104),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7555 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),Z4856,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5826,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R Z6748 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3633,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z981 20),(R (R Z5024 u38 38) u102 102),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z2055 u36 36),Z6068,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2878,(R Z7024 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z401 u104 104),Z3817,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1268 90),Z5185,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2192 44),(R Z6226 u82 82),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3057 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z593,Z4502,Z593,Z593⟩,⟨Z1470,Z5691,Z1470,Z1470⟩,⟨Z2397,Z6460,Z2397,Z2397⟩,⟨(R u63 Z3235 63),(R Z7392 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,(R Z7657 u116 116),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4887,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1798 100),Z5846,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2727 113),(R Z6794 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),Z5044,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2119,Z6130,Z2119,Z2119⟩,⟨(R u49 Z2932 49),(R Z7085 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5463,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u44 Z2255 44),(R Z6282 u116 116),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7245 u82 82) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4602 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),Z5726,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2478,(R Z6560 u116 116),Z2478,Z2478⟩,⟨(R u127 Z3257 127),(R Z7491 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R Z7716 u104 104),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4916,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,Z5869,Z1886,Z1886⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6845 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3726,Z300,Z300⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5116,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2143,Z6168,Z2143,Z2143⟩,⟨Z2977,Z7159,Z2977,Z2977⟩⟩,⟨⟨(R u90 Z491 90),Z4002,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1388,Z5504,Z1388,Z1388⟩,⟨Z2338,(R Z6359 u88 88),Z2338,Z2338⟩,⟨Z3177,(R Z7279 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z688,Z4710,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5790 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6600,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R Z7512 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R Z7805 u116 116),(R u65 Z126 65)⟩,⟨Z963,Z4990,Z963,Z963⟩,⟨Z2002,Z6008,Z2002,Z2002⟩,⟨(R u127 Z2841 127),(R Z6916 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z3763,Z353,Z353⟩,⟨(R u20 Z1188 20),(R (R Z5159 u38 38) u102 102),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2169,(R Z6196 u82 82),Z2169,Z2169⟩,⟨Z3005,(R Z7184 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4153 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1421 90),Z5645,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2361,(R Z6396 u88 88),Z2361,Z2361⟩,⟨Z3211,(R (R Z7313 u88 88) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z718,(R (R Z4804 u38 38) u102 102),Z718,Z718⟩,⟨Z1648,(R (R Z5806 u38 38) u102 102),Z1648,Z1648⟩,⟨(R u49 Z2543 49),Z6668,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7531 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R Z7563 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R (R Z4869 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1752 100),Z5833,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2635 113),(R Z6754 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z985 20),(R (R Z5028 u38 38) u102 102),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2095,(R Z6092 u116 116),Z2095,Z2095⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7041 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3828,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1287,Z5191,Z1287,Z1287⟩,⟨(R Z2236 u108 108),(R Z6231 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,(R (R Z7224 u82 82) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z603,(R (R Z4518 u38 38) u102 102),Z603,Z603⟩,⟨Z1496,Z5704,Z1496,Z1496⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R Z7400 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z7669 u104 104),Z35⟩,⟨(R u15 Z768 15),Z4893,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,Z5852,Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z258,Z3689,Z258,Z258⟩,⟨(R u86 Z1057 86),Z5049,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2130,Z6140,Z2130,Z2130⟩,⟨(R u113 Z2947 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1341,(R (R Z5477 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6292,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3128 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4618 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5736,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2504 u104 104),Z6567,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R Z7730 u116 116),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4920,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),(R Z5887 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2794 86),(R Z6868 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3735,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1141,(R (R Z5129 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u44 Z2147 44),(R Z6176 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2989 u26 26),Z7169,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),Z4034,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1393,Z5591,Z1393,Z1393⟩,⟨Z2343,(R Z6364 u88 88),Z2343,Z2343⟩,⟨Z3194,(R Z7289 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z693,Z4733,Z693,Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5794 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6619 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),(R Z7518 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R (R Z7831 u104 104) u116 116),(R u65 Z130 65)⟩,⟨(R Z967 u84 84),Z5001,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2024 u104 104),(R Z6020 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6948 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z366,Z3771,Z366,Z366⟩,⟨Z1192,(R (R Z5163 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2179,(R (R Z6206 u82 82) u104 104),Z2179,Z2179⟩,⟨(R u90 Z3010 90),(R (R Z7188 u82 82) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z544 79),Z4174,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1427,Z5657,Z1427,Z1427⟩,⟨Z2375,Z6402,Z2375,Z2375⟩,⟨Z3220,(R Z7319 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z722,Z4810,Z722,Z722⟩,⟨(R Z1656 u88 88),(R (R Z5810 u38 38) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2547 49),(R Z6692 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R Z7538 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R (R Z7615 u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R (R Z4874 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1782,Z5838,Z1782,Z1782⟩,⟨Z2658,(R Z6762 u82 82),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z221 65),Z3647,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z989 20),Z5035,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2107,Z6108,Z2107,Z2107⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7049 u82 82),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3832,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),Z5447,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2241,(R Z6240 u88 88),Z2241,Z2241⟩,⟨(R u44 Z3091 44),(R (R Z7231 u82 82) u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z613 u108 108),Z4538,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1503,(R (R Z5717 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6536,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7410 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,Z7677,(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4901,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5857,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2745 113),(R Z6805 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3696,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),Z5053,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2135,Z6155,Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R Z7125 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z481,Z3879,Z481,Z481⟩,⟨Z1364,Z5490,Z1364,Z1364⟩,⟨Z2303,Z6320,Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R Z7264 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4650,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1541 86),Z5741,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2511 49),Z6579,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z7503 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3557,(R Z7763 u116 116),(R u1 Z92 1)⟩,⟨Z917,Z4962,Z917,Z917⟩,⟨(R Z1919 u102 102),(R Z5964 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6887 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3741,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1167,Z5136,Z1167,Z1167⟩,⟨(R u44 Z2151 44),(R (R Z6180 u82 82) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2994,(R (R Z7174 u82 82) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4086 u38 38) u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1401,Z5606,Z1401,Z1401⟩,⟨Z2348,(R (R Z6375 u88 88) u104 104),Z2348,Z2348⟩,⟨Z3198,(R Z7293 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z702,Z4747,Z702,Z702⟩,⟨Z1617,(R (R Z5798 u38 38) u102 102),Z1617,Z1617⟩,⟨(R u113 Z2535 113),(R Z6632 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),(R Z7522 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3614,(R Z7850 u116 116),(R u20 Z153 20)⟩,⟨(R u20 Z973 20),Z5007,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2029,Z6030,Z2029,Z2029⟩,⟨Z2860,(R Z6955 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z375,Z3795,Z375,Z375⟩,⟨Z1202,Z5173,Z1202,Z1202⟩,⟨(R Z2183 u108 108),(R Z6212 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4434 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1436 90),(R (R Z5672 u38 38) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2381,Z6416,Z2381,Z2381⟩,⟨Z3224,(R Z7350 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),Z4843,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5814 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6703 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3376,(R Z7544 u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7640 u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4882,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),Z5842,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R Z6776 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,Z5039,Z1023,Z1023⟩,⟨Z2112,Z6118,Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R Z7054 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1327 90),Z5458,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2248 44),Z6264,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7236 u82 82),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4594 u38 38) u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5721 u38 38) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6555,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7470 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3514,(R Z7694 u116 116),(R u1 Z43 1)⟩,⟨(R u79 Z792 79),Z4910,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5862,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R Z2774 u38 38),(R Z6832 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u86 Z285 86),Z3703,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5090,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2139 44),(R Z6160 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2966,(R Z7142 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R Z485 u26 26),Z3886,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1371,Z5495,Z1371,Z1371⟩,⟨Z2319,(R Z6340 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,Z4666,Z676,Z676⟩,⟨(R u90 Z1545 90),Z5750,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2519 49),(R Z6591 u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3270 63),(R Z7508 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R Z7784 u116 116),(R u65 Z115 65)⟩,⟨Z937,Z4984,Z937,Z937⟩,⟨Z1977,Z5992,Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6901 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3758,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),Z5145,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2155,(R Z6188 u82 82),Z2155,Z2155⟩,⟨(R u90 Z3001 90),(R Z7178 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4114,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u20 Z1411 20),(R (R Z5623 u38 38) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2354,(R (R Z6390 u88 88) u116 116),Z2354,Z2354⟩,⟨Z3202,(R Z7308 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z714,Z4757,Z714,Z714⟩,⟨Z1630,(R (R Z5802 u38 38) u102 102),Z1630,Z1630⟩,⟨(R u113 Z2539 113),Z6659,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,(R Z7527 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3618,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z977 20),Z5011,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2050,(R Z6036 u82 82),Z2050,Z2050⟩,⟨Z2871,Z6978,Z2871,Z2871⟩⟩,⟨⟨Z379,Z3811,Z379,Z379⟩,⟨(R u90 Z1262 90),Z5178,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2187,(R (R Z6221 u82 82) u116 116),Z2187,Z2187⟩,⟨(R u127 Z3049 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4470,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1452,(R (R Z5677 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2390,Z6444,Z2390,Z2390⟩,⟨Z3228,(R Z7374 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4850 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5819,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6712,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3394,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R Z7556 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4857,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5827,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3635,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z982 20),(R (R Z5025 u38 38) u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6079,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2881,(R Z7035 u116 116),Z2881,Z2881⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3823,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),Z5187,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2197 44),(R Z6227 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3061 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z594,Z4506,Z594,Z594⟩,⟨Z1471,Z5692,Z1471,Z1471⟩,⟨(R Z2398 u102 102),(R Z6482 u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3237 63),Z7394,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,(R Z7660 u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),Z4890,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1799 100),Z5847,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2731 113),(R Z6795 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3684,Z244,Z244⟩,⟨(R u86 Z1051 86),Z5045,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,Z6132,Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R Z7087 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5473 u38 38) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2258 44),(R Z6283 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7246 u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4605 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1533 90),Z5729,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6562,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3258 127),(R Z7493 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,Z7722,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4917,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),Z5870,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2783 86),(R Z6856 u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3727,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5118 u38 38) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2144,(R Z6170 u82 82),Z2144,Z2144⟩,⟨Z2986,(R Z7160 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z492,Z4006,Z492,Z492⟩,⟨Z1389,Z5506,Z1389,Z1389⟩,⟨Z2339,(R Z6360 u88 88),Z2339,Z2339⟩,⟨Z3182,(R (R Z7280 u82 82) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z689,Z4714,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5791 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6604 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z7514 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7816 u116 116),(R u65 Z127 65)⟩,⟨(R Z964 u84 84),Z4991,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2016,Z6015,Z2016,Z2016⟩,⟨(R u127 Z2846 127),(R Z6918 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z357,Z3764,Z357,Z357⟩,⟨(R u20 Z1189 20),(R (R Z5160 u38 38) u102 102),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2170,(R Z6200 u82 82),Z2170,Z2170⟩,⟨(R u90 Z3006 90),(R (R Z7185 u82 82) u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4154 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1423 90),Z5648,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2364,(R Z6398 u88 88),Z2364,Z2364⟩,⟨Z3214,(R Z7316 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z719,Z4806,Z719,Z719⟩,⟨(R Z1653 u88 88),(R (R Z5807 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2544 49),Z6670,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R Z7532 u88 88) u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,(R (R Z7564 u88 88) u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R (R Z4870 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1753 100),Z5834,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2636 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z986 20),Z5030,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2096,Z6100,Z2096,Z2096⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7042 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,⟨(R u90 Z1315 90),Z5192,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2237 u108 108),(R Z6232 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,(R Z7225 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z605,(R (R Z4520 u38 38) u102 102),Z605,Z605⟩,⟨Z1497,Z5705,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6496,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7401 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R (R Z7670 u104 104) u116 116),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),Z4898,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1809,Z5853,Z1809,Z1809⟩,⟨(R u113 Z2739 113),(R Z6802 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3690,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),Z5050,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2131,(R Z6144 u104 104),Z2131,Z2131⟩,⟨(R u113 Z2952 113),(R Z7093 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z470,Z3873,Z470,Z470⟩,⟨Z1343,(R (R Z5478 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6300,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3136 63),(R Z7255 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4630,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1538 90),Z5737,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6568,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3263 127),(R Z7499 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z88,Z3542,(R (R Z7751 u104 104) u116 116),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z4953,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z5942 u116 116),Z1911,Z1911⟩,⟨(R u86 Z2797 86),(R Z6878 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3737,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1142,Z5131,Z1142,Z1142⟩,⟨(R u44 Z2148 44),(R (R Z6177 u82 82) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2990 u26 26),(R Z7170 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z498,Z4038,Z498,Z498⟩,⟨Z1394,Z5596,Z1394,Z1394⟩,⟨Z2344,(R Z6368 u88 88),Z2344,Z2344⟩,⟨Z3195,(R (R Z7290 u82 82) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z694,Z4740,Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5795 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6620 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z139,Z3602,(R Z7837 u116 116),Z139⟩,⟨Z969,(R (R Z5003 u38 38) u102 102),Z969,Z969⟩,⟨(R Z2025 u104 104),Z6023,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6949 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z369,Z3773,Z369,Z369⟩,⟨(R u20 Z1199 20),(R (R Z5164 u38 38) u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2180,(R (R Z6208 u82 82) u104 104),Z2180,Z2180⟩,⟨(R u90 Z3011 90),(R Z7194 u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4334 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1430,Z5659,Z1430,Z1430⟩,⟨Z2377,Z6410,Z2377,Z2377⟩,⟨Z3221,Z7321,Z3221,Z3221⟩⟩,⟨⟨Z723,Z4811,Z723,Z723⟩,⟨(R Z1657 u88 88),(R (R Z5811 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2548 49),Z6695,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,(R (R Z7539 u88 88) u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7630 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R (R Z4875 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,Z5839,Z1783,Z1783⟩,⟨(R u20 Z2662 20),(R Z6763 u82 82),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3649,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z990 20),Z5036,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2108,Z6110,Z2108,Z2108⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z7050 u82 82) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3842,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1321 90),Z5453,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2243 44),Z6248,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3093,(R Z7232 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z614 u108 108),Z4542,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1504,(R (R Z5718 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6540,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),Z7412,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7682 u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z789 79),Z4902,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5858,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2750,Z6818,Z2750,Z2750⟩⟩,⟨⟨Z275,Z3697,Z275,Z275⟩,⟨(R u86 Z1111 86),Z5054,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2136,Z6156,Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z7131,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3880,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1366,Z5491,Z1366,Z1366⟩,⟨Z2313,Z6328,Z2313,Z2313⟩,⟨(R u127 Z3153 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4657,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,Z5747,Z1542,Z1542⟩,⟨(R u49 Z2514 49),Z6580,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),(R Z7504 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3559,Z7765,(R u1 Z100 1)⟩,⟨(R u20 Z922 20),Z4964,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1920 u102 102),Z5968,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z6893,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3745,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1168,(R (R Z5139 u38 38) u102 102),Z1168,Z1168⟩,⟨(R u44 Z2152 44),(R Z6182 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z2995 90),(R Z7175 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4098,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u20 Z1402 20),(R (R Z5618 u38 38) u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2349,(R Z6378 u88 88),Z2349,Z2349⟩,⟨Z3199,Z7296,Z3199,Z3199⟩⟩,⟨⟨Z706,Z4749,Z706,Z706⟩,⟨Z1627,(R (R Z5799 u38 38) u102 102),Z1627,Z1627⟩,⟨(R u113 Z2536 113),(R Z6640 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R Z7523 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3615,(R Z7852 u116 116),(R u20 Z158 20)⟩,⟨(R u20 Z974 20),Z5008,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2038,Z6032,Z2038,Z2038⟩,⟨Z2862,(R (R Z6956 u88 88) u116 116),Z2862,Z2862⟩⟩,⟨⟨Z376,Z3797,Z376,Z376⟩,⟨Z1235,Z5174,Z1235,Z1235⟩,⟨(R Z2184 u108 108),(R Z6218 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4450,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1439,(R (R Z5673 u38 38) u102 102),Z1439,Z1439⟩,⟨Z2384,Z6420,Z2384,Z2384⟩,⟨Z3225,(R Z7359 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z734 15),Z4845,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5815 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6704 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R Z7545 u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7646,(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z4883,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),Z5843,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),(R Z6779 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3666,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1044 u22 22),Z5040,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2113,Z6120,Z2113,Z2113⟩,⟨(R u49 Z2921 49),(R Z7065 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3848,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1330 90),Z5460,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2249 44),(R Z6268 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3119 u116 116),(R Z7237 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z618,(R (R Z4596 u38 38) u102 102),Z618,Z618⟩,⟨(R u86 Z1528 86),(R (R Z5722 u38 38) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2454,Z6556,Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R Z7486 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z7696,(R u1 Z44 1)⟩,⟨(R u79 Z793 79),(R (R Z4912 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5864,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6835,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z287 86),Z3704,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5091,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 Z2140 44),Z6162,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2968,(R Z7154 u104 104),Z2968,Z2968⟩⟩,⟨⟨Z486,Z3927,Z486,Z486⟩,⟨Z1375,Z5496,Z1375,Z1375⟩,⟨Z2326,Z6348,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R (R (R Z7275 u82 82) u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z677,Z4678,Z677,Z677⟩,⟨(R u86 Z1546 86),Z5751,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2524 49),(R Z6592 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R (R Z7509 u88 88) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R Z7794 u116 116),(R u65 Z116 65)⟩,⟨Z960,Z4986,Z960,Z960⟩,⟨Z1978,Z5996,Z1978,Z1978⟩,⟨(R u127 Z2834 127),(R (R Z6903 u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3759,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),Z5146,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,(R Z6190 u82 82),Z2156,Z2156⟩,⟨Z3002,(R Z7179 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z507,Z4138,Z507,Z507⟩,⟨(R u20 Z1412 20),Z5635,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2355,(R (R Z6391 u88 88) u116 116),Z2355,Z2355⟩,⟨Z3203,(R Z7309 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z715,(R (R Z4759 u38 38) u102 102),Z715,Z715⟩,⟨Z1631,(R (R Z5803 u38 38) u102 102),Z1631,Z1631⟩,⟨(R u113 Z2540 113),Z6660,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R (R Z7528 u88 88) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3619,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u20 Z978 20),(R (R Z5021 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6040,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2872,(R Z6985 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z380,Z3813,Z380,Z380⟩,⟨(R u90 Z1264 90),Z5179,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2188 u108 108),(R (R Z6222 u82 82) u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4478 u38 38) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1454,(R (R Z5678 u38 38) u102 102),Z1454,Z1454⟩,⟨Z2393,Z6448,Z2393,Z2393⟩,⟨Z3229,Z7375,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z743 79),Z4852,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5821,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R Z6717 u88 88),Z2594,Z2594⟩,⟨Z3395,(R (R Z7550 u88 88) u104 104),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32458 ok32458)
