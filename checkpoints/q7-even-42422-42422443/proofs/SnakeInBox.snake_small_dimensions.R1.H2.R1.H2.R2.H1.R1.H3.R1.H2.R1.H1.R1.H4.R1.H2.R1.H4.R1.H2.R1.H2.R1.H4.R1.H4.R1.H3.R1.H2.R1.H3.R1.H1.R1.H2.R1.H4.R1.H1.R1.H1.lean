import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s39863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 118759604551736) (lf 57349)) (node (lf 12953329821) (lf 131954482479188) (lf 12953329821) (lf 12953329821)) (node (lf 127007486173319) (lf 7084387492795500675124) (lf 127007486173319) (lf 127007486173319)) (node (lf 9076870068535266164902) (lf 122607492530226) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3309929) (lf 972875381953134642) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 109961632088092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738445) (lf 1116998268757901376) (lf 14832738445) (lf 14832738445)) (node (lf 16175194345) (lf 76974940848136) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 972885277557784644) (lf 5570207763)) (node (lf 135802102669491) (lf 15032746024) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 105015306608690) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 7453313345080875483148) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550643867) (lf 109963377926198) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 918833285130780716) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890863261) (lf 1004418175557320724) (lf 123709890863261) (lf 123709890863261)) (node (lf 1827007) (lf 8560117993903508357140) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1335435) (lf 3473729) (lf 118760409858116) (lf 1335435)) (node (lf 30239724216359) (lf 6641530507245635469328) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874296258756) (lf 1008918478797242420) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1117024664621465828) (lf 1004413780731969604) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42334217707533) (lf 3539321) (lf 8560172056890246201400) (lf 42334217707533)) (node (lf 92487031319406406267060242) (lf 900818891990007836) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843434573) (lf 15034024020) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 111059801817096) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645083369476) (lf 15033720872) (lf 990902974870585418) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 109963377033256) (lf 66524816023607) (lf 66524816023607)) (node (lf 189124053770326) (lf 882780300131205128) (lf 189124053770326) (lf 189124053770326)) (node (lf 9445854496202495295672) (lf 882782498147827724) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86322065875085) (lf 123158390063162) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 105558753935404) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 12819333180) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 1098959680724140052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 15570108496) (lf 13221601413)) (node (lf 57727112241161) (lf 109960826814480) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509478091) (lf 918844287360794678) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772246187) (lf 1044943972181205062) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095354028164) (lf 837759150552727568) (lf 7305793462074738245692) (lf 918820095354028164)) (node (lf 64325524299827) (lf 918844285615964188) (lf 64325524299827) (lf 64325524299827)) (node (lf 1089990970954113218) (lf 8043744298613848326220) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1117027414004498612) (lf 909801896888844296) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429642899) (lf 10939433004) (lf 9003002015344788996178) (lf 14429642899)) (node (lf 16711688377) (lf 119860189937704) (lf 16711688377) (lf 16711688377)) (node (lf 50033349713947) (lf 14966423564) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846135485) (lf 1098955282677628940) (lf 16846135485) (lf 16846135485))) (node (node (lf 6936696433977169445004) (lf 113263120769102) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 1117004865827602476) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 14497079384) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 111061815083046) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3178841) (lf 8560118003799113007142) (lf 13356032135)) (node (lf 33538124898317) (lf 1008918476381323280) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458688581) (lf 918844287629230138) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194287) (lf 134155384815696) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 89620666974236) (lf 1098981670956695612) (lf 1187857)) (node (lf 134702859460757) (lf 1080949679992766492) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672078421) (lf 1080981565829988436) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440393833) (lf 101164465455116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416458889) (lf 927848737299611694) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150620029098) (lf 123159664312360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 1044912086343999500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 118757188632596) (lf 974943) (lf 974943))) (node (node (lf 1826977) (lf 1080976071694614604) (lf 1826977) (lf 1826977)) (node (lf 8412634141899923931268) (lf 837765193840148526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007269) (lf 1004411579695415334) (lf 2007269) (lf 2007269)) (node (lf 3260711) (lf 101167015591986) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 107764756545596) (lf 155655)) (node (lf 1843361) (lf 1080981571400237142) (lf 1843361) (lf 1843361)) (node (lf 8486466154191170060422) (lf 900825490670485556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044900) (lf 1004413779926663224) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3457393) (lf 7453331383668640809016) (lf 10403029131)) (node (lf 16174817425) (lf 1116978477548240924) (lf 16174817425) (lf 16174817425)) (node (lf 61028331806791) (lf 1117015865776078912) (lf 61028331806791) (lf 61028331806791)) (node (lf 1990771) (lf 8117197971152999383048) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 1116999920441557020) (lf 7969939303522319876164) (lf 10403094675)) (node (lf 135801968418983) (lf 819754091852234792) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 120959097626716) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 8117396131735627300876) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627467) (lf 107214598209590) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 123157382332460) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 1004423673115541524) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 7748479269057321205780) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 13288210502) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 8043483056850111528976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874296258696) (lf 123157382594612) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1117024664621449416) (lf 972885278027612228) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 81000834017453136196747268) (lf 3359103) (lf 7969903268128231079992) (lf 81000834017453136196747268)) (node (lf 133603213615283) (lf 6863008536317934354460) (lf 133603213615283) (lf 133603213615283)) (node (lf 1513271052884099148) (lf 123159665246294) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 13724918087124272316500) (lf 120955406614536) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 99516339626131) (lf 95668450738220) (lf 9002956974950468698186) (lf 99516339626131)) (node (lf 66524279119913) (lf 864793387331960872) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272279) (lf 945830694914506760) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 8560172032700990390284) (lf 2056427) (lf 2056427))) (node (node (lf 121506572230797) (lf 109964250579008) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806208975238779568160) (lf 113263120072748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 827459) (lf 14966882372) (lf 827459) (lf 827459)) (node (lf 3285391) (lf 9002956945263654748180) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 134154512400466) (lf 2617319431)) (node (lf 32438747504683) (lf 1116971880478507024) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 918834385179476022) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974501) (lf 1004418179181199434) (lf 1974501) (lf 1974501))) (node (node (lf 5301739535) (lf 918823943845543952) (lf 7969876248729490063420) (lf 5301739535)) (node (lf 64325255864341) (lf 1117002669220626460) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929206034056095482002) (lf 1117015866581385292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 8117513223126915891208) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 119859854393388) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 927853678659469352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 846753702135431180) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105533) (lf 8117540246923703418892) (lf 2105533) (lf 2105533))) (node (node (lf 8117414155484147122316) (lf 117661167542358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 15033073708) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 14764728412) (lf 1925283) (lf 1925283)) (node (lf 3227925) (lf 120957419880486) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 8560199068592405823526) (lf 9740061023700435124228)) (node (lf 25841409253391) (lf 8043708236831480463376) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 981886979388637242) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1004423677276291154) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512728588) (lf 878297595318222876) (lf 8117540273311982485564) (lf 10035389081661512728588)) (node (lf 1098979476296319124) (lf 1117015863360159772) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327403610133) (lf 136354475212884) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305946681) (lf 111060070252556) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 828750302433935496) (lf 1080959579020197934) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1548349) (lf 1117012562409111592) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 1004393986301149204) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 7231871355800711905300) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 963883583041880142) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511682) (lf 1008919577906233390) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 1044926379995160614) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 111062620389426) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 115461338054716) (lf 1204357)) (node (lf 1335331) (lf 1080983770423492698) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 927851486481334324) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860028456) (lf 1004421476508172344) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624270987) (lf 3178869) (lf 8117414170323392626744) (lf 13624270987)) (node (lf 131954281660560) (lf 864776894657429532) (lf 131954281660560) (lf 131954281660560)) (node (lf 113813078204559) (lf 1080976074177642572) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 9002677715489687502856) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 100066497314856) (lf 8117540277710028996676) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 918833285130780712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1004384089891045384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 7305757406889440149516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 864793393975787578) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 123157516566572) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 14966636582) (lf 1843423) (lf 1843423)) (node (lf 2105569) (lf 7748515297854340235284) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 115462277578826) (lf 4630585349)) (node (lf 127005875298439) (lf 810727101253877776) (lf 127005875298439) (lf 127005875298439)) (node (lf 58829174317131) (lf 1080987067951743028) (lf 58829174317131) (lf 58829174317131)) (node (lf 1958123) (lf 1099000917779185732) (lf 1958123) (lf 1958123))) (node (node (lf 86321394720901) (lf 3506559) (lf 1044936275599687736) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 837755298235498524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 50033618231379) (lf 136354475868280) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724904574675183108148) (lf 6936804508817045258248) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 810733704834072708) (lf 102265520603180) (lf 1098993765584617552) (lf 810733704834072708)) (node (lf 12416639157) (lf 109964048203816) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930377) (lf 990866691188293640) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846315707) (lf 7748542315054057996300) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 927848738507571264) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 15034023980) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106994141370981130044981282) (lf 13557555274) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 9003001981259928535060) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 127558113624156) (lf 9597689991)) (node (lf 129205167055019) (lf 7527136352371890192400) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 1116992771199762486) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957100675276) (lf 1004423676739420234) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 11745239183) (lf 107212048072720) (lf 7969885255928744820796) (lf 11745239183)) (node (lf 101716973740181) (lf 8043699236229295472668) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369429) (lf 1117005965339295822) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 666609716033650700) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563860617) (lf 136352529055788) (lf 14563860617) (lf 14563860617)) (node (lf 138001394393267) (lf 123158993141800) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855819) (lf 909804096918732812) (lf 138003407855819) (lf 138003407855819)) (node (lf 16443482301) (lf 93468420816916) (lf 16443482301) (lf 16443482301))) (node (node (lf 778273) (lf 131954818441328) (lf 778273) (lf 778273)) (node (lf 11953940565911115702338) (lf 123159932780588) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 8929278100447367282850) (lf 15571083368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 101166478721066) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9731907719) (lf 3277149) (lf 6936804527508742930474) (lf 9731907719)) (node (lf 11745452199) (lf 8043744265628499492880) (lf 11745452199) (lf 11745452199)) (node (lf 13758980293) (lf 109964048367680) (lf 13758980293) (lf 13758980293)) (node (lf 13577380161132323209296) (lf 1004423677678944344) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956873) (lf 837759151358033948) (lf 9003056046445689634876) (lf 9731956873)) (node (lf 31339772796967) (lf 102258474057768) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1080987070501879898) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643491687329514818043960) (lf 127552744914956) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972878685320429704) (lf 837768497676632116) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 33539064504365) (lf 810743593928343596) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567303803253391388) (lf 882786897200971796) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 2056431) (lf 7748434233061047418900) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 123159128334414) (lf 1564815) (lf 1564815)) (node (lf 118211393167559) (lf 1008926174976098350) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 1004418177033715754) (lf 16577798375) (lf 16577798375)) (node (lf 3506477) (lf 120958225186866) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 134153036005436) (lf 1204359)) (node (lf 1368227) (lf 136354475565176) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 1080973873812209716) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 1004410481660166204) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 882806687403638840) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 1116978477548273692) (lf 32439284441139) (lf 32439284441139)) (node (lf 999912930287337614) (lf 981897981886939214) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 101164197019656) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 13423370280) (lf 7748542346939895201862) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 981883680853491752) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 14966390792) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360888) (lf 7969840193544191967244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569869) (lf 927843788759089210) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 102260219002924) (lf 516155) (lf 516155)) (node (lf 141302345474265) (lf 12819251250) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249018049) (lf 945837291111841812) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 134153975529546) (lf 9463472261)) (node (lf 1035927981061849222) (lf 123154966315024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 7527136373262611120182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 972886377539240006) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 89619861667856) (lf 9002956965054864048184) (lf 702640716170477700)) (node (lf 33538930286643) (lf 7527136358968959959068) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020456222074355730) (lf 1008919579919499340) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114405) (lf 8560117987306438590472) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237127) (lf 112161125400620) (lf 1098999263142838352) (lf 1237127)) (node (lf 16711622839) (lf 1116998268757737512) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570696) (lf 666609717040283660) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056437) (lf 9002920912068589207564) (lf 2056437) (lf 2056437))) (node (node (lf 103914386137229) (lf 123158390112320) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526433) (lf 112155823800364) (lf 12953526433) (lf 12953526433)) (node (lf 1876163) (lf 1826896) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 101166210285606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3342675) (lf 7305676356389798494246) (lf 11208351879)) (node (lf 1053944579064422562) (lf 981894679593959440) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1679437) (lf 900825491073138746) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 122610042732624) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 123156242235408) (lf 8117477222917199183932) (lf 11745222791)) (node (lf 134702322573461) (lf 8043708243428550230044) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 1080987069696573518) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 9002677717688710758412) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942549) (lf 864786796906020910) (lf 14563942549) (lf 14563942549)) (node (lf 138001260109995) (lf 1117005965339246632) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675210) (lf 1004418175020449804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 107762072190996) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 112163272949836) (lf 1319067) (lf 1319067)) (node (lf 97926681115943859833552900) (lf 6862999539014284247086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1004400584578973734) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 118758665027626) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490004101) (lf 3309923) (lf 8560118010396182773810) (lf 13490004101)) (node (lf 16040452263) (lf 1117015862554853392) (lf 16040452263) (lf 16040452263)) (node (lf 13758980237) (lf 1008918479602548800) (lf 13758980237) (lf 13758980237)) (node (lf 13577380161132323209296) (lf 1099000919121363032) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10805715081) (lf 918841536836894748) (lf 7969903274725300846660) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 113254932512808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 122605479125012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554777) (lf 7969759128750899150860) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107144219) (lf 981891933230809140) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 819754091852234796) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853197) (lf 909808494965243924) (lf 14832853197) (lf 14832853197)) (node (lf 2023647) (lf 828743700665794580) (lf 2023647) (lf 2023647))) (node (node (lf 4362346525) (lf 117660831105108) (lf 4362346525) (lf 4362346525)) (node (lf 118210990497927) (lf 7527091336166825705524) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 882803389875388466) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 107764488110136) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3326259) (lf 120958627840056) (lf 90117)) (node (lf 15100813469) (lf 136352529055828) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489772093634) (lf 900822192135553076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 1004418177570586674) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3342697) (lf 9002956961756329164850) (lf 5033271307)) (node (lf 12953444497) (lf 918820090991149084) (lf 12953444497) (lf 12953444497)) (node (lf 990904631520952460) (lf 1008923977160769600) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248952553) (lf 6789032397843495747592) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422773267) (lf 123156242333724) (lf 990899676335702084) (lf 3422773267)) (node (lf 101717107859607) (lf 136347495268392) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 105015977697340) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283625) (lf 828739302619283468) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 109964250497078) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 927840484519739436) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 972858889748545556) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 9002839851673342902292) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3506497) (lf 120959433146436) (lf 1597579)) (node (lf 56628003282983) (lf 900805697044971536) (lf 56628003282983) (lf 56628003282983)) (node (lf 972888033719779464) (lf 1008919578308886580) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080992019110461640) (lf 122608700489796) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 3187075) (lf 9002893914660080746552) (lf 42334217805837)) (node (lf 102816619602099) (lf 7527082315773431414812) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523155985) (lf 131954818023508) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 9127460872) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371454885892) (lf 15033983016) (lf 1044946171204337738) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 918834384642424872) (lf 66524279136297) (lf 66524279136297)) (node (lf 189124053770324) (lf 891787499385962504) (lf 189124053770324) (lf 189124053770324)) (node (lf 2056315) (lf 7748515293456293724172) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 1080966176089964602) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 123158187737132) (lf 1564855) (lf 1564855)) (node (lf 1153045214564909216) (lf 14966816828) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 7969939277134040809492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 16375513168) (lf 13221666949)) (node (lf 57728185999369) (lf 918813493921415184) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813212455051) (lf 109963377279030) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974507) (lf 1099000917913403462) (lf 1974507) (lf 1974507))) (node (node (lf 918820095555379332) (lf 878307490117713936) (lf 7453367414664683094076) (lf 918820095555379332)) (node (lf 64324987412501) (lf 109961632448540) (lf 64324987412501) (lf 64324987412501)) (node (lf 981902380672499858) (lf 1008923977966075980) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 7748542312855034740744) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 13086916652) (lf 9003056058540317540434) (lf 12282159239)) (node (lf 1116998273120780468) (lf 15034023976) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608357357961242) (lf 747674510333100044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105589) (lf 7969939272735994298380) (lf 2105589) (lf 2105589))) (node (node (lf 8117288054694580748428) (lf 113263121031246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 123159127375916) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 14496292952) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 11140726822) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7305658333200028598407) (lf 3211609) (lf 7748515307749944885286) (lf 7305658333200028598407)) (node (lf 1351112876580225036) (lf 9150503874056812068880) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 42336231399437) (lf 109963645714490) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 972892974609006674) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898509) (lf 89620667007004) (lf 7969939299124273365052) (lf 44531361898509)) (node (lf 846777897163571348) (lf 1008923974744850460) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51133264076821) (lf 123159932780628) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926621122665) (lf 103363488743436) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14563942537) (lf 107214061338670) (lf 14563942537) (lf 14563942537)) (node (lf 9224227824150620029082) (lf 1080981565829988392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 12819005460) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 120956211920916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 1080976073842098252) (lf 1269911) (lf 1269911)) (node (lf 1026930679425286276) (lf 918844286823923758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876165) (lf 1004418176765280294) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 103366038880306) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 108864268189756) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 1117010368419266646) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 864790090139303988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 122607895183416) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476770955) (lf 3482023) (lf 846777890384609336) (lf 11476770955)) (node (lf 12886327440) (lf 783712100156801052) (lf 12886327440) (lf 12886327440)) (node (lf 100949364644900102929465358) (lf 112163608494156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 81372987424776) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 10939105320) (lf 8117513256112264724548) (lf 12013707411)) (node (lf 135801968320663) (lf 837768490630152232) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 630578720997998600) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 8560117989505461846028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111115) (lf 123157517459510) (lf 14698111115) (lf 14698111115)) (node (lf 106115557138589) (lf 1080962874132037676) (lf 106115557138589) (lf 106115557138589)) (node (lf 778331) (lf 1044916484390510612) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 7969840197942238478356) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3195205) (lf 118760544075846) (lf 1089541)) (node (lf 100617059360903) (lf 1008892088101863440) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874296242312) (lf 1080962874132299828) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1925227) (lf 1004421477313478724) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 3383707) (lf 945857082321141816) (lf 86321394720907)) (node (lf 133603213631667) (lf 819740899725983772) (lf 133603213631667) (lf 133603213631667)) (node (lf 1513254010252525584) (lf 1117010368754810966) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 13724918087124272316468) (lf 127552476479496) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537312389) (lf 107214061027372) (lf 8117540281008563880010) (lf 10537312389)) (node (lf 66524816023593) (lf 109963645501480) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762043081) (lf 1004418174752014344) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056411) (lf 9002893890470824935436) (lf 2056411) (lf 2056411))) (node (node (lf 121508719730843) (lf 918839888039215168) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601592) (lf 13422460972) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876647) (lf 13289119814) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 8117540251321749930004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 120960775323736) (lf 4764803079)) (node (lf 58827026571307) (lf 900818891184701456) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410416439435) (lf 9150503894947532996662) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175112397) (lf 972888576562495562) (lf 16175112397) (lf 16175112397))) (node (node (lf 5301985295) (lf 918841536031588368) (lf 8117450201319434911804) (lf 5301985295)) (node (lf 64325524299797) (lf 7600977378459460927516) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133264076883) (lf 963883575726997582) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130803) (lf 9002956938666584981512) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416376981) (lf 15033720876) (lf 12416376981) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 112155823800360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 882782499154460684) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248788669) (lf 9002983962463372509196) (lf 17248788669) (lf 17248788669))) (node (node (lf 8117414157133615890572) (lf 119860190797914) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663171) (lf 136347495596076) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 14967079004) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 127554489745446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188972292462395396) (lf 3490139) (lf 8560235097389424853030) (lf 1188972292462395396)) (node (lf 11142112669538808283150) (lf 1008919575892967440) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132727140365) (lf 123157785247802) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 1044950569250971730) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728584) (lf 810737553593761820) (lf 8560262131081817030716) (lf 10035389081661512728584)) (node (lf 1098981675319574676) (lf 95660598984744) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327672045637) (lf 1008926177660452950) (lf 64327672045637) (lf 64327672045637)) (node (lf 66527500640313) (lf 9395896332) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 972865490509791368) (lf 1080971124630487086) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738222026805) (lf 131956428636200) (lf 35738222026805) (lf 35738222026805)) (node (lf 51132995575837) (lf 1004400583371014164) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105567) (lf 7748380189865518874644) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 981897979403911246) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 981880382318870574) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 1004400584847409194) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 11946033202) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 118759872987196) (lf 1335429)) (node (lf 319523) (lf 1117012567442522202) (lf 319523) (lf 319523)) (node (lf 128107668906183) (lf 109963243061300) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803303) (lf 1044940129259290680) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3195253) (lf 8560136028093227171896) (lf 11476885643)) (node (lf 131954281660560) (lf 109961632120860) (lf 131954281660560) (lf 131954281660560)) (node (lf 131405532717199) (lf 1117004871196672076) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 91268592222216) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 102265520603176) (lf 8560262135479863541828) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 927840484519739432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 9127321608) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 7453331359479384997900) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537050976269) (lf 109963646361658) (lf 33537050976269) (lf 33537050976269)) (node (lf 864795044787683484) (lf 1116992771199516716) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1827035) (lf 12819185706) (lf 1827035) (lf 1827035)) (node (lf 2105537) (lf 7969876226739257507860) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 118760812511306) (lf 1409392645)) (node (lf 819750800901554310) (lf 109960826781712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 1117015864970772532) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056427) (lf 909835982755938374) (lf 2056427) (lf 2056427))) (node (node (lf 112709673787525) (lf 3539327) (lf 1098979471933440056) (lf 112709673787525)) (node (lf 8929061900174174208146) (lf 1008908581581832220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102158438020456222141603906) (lf 1117024662405972080) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087123332661300) (lf 7231952413996934955016) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1237015) (lf 105564055535660) (lf 990910671452045392) (lf 1237015)) (node (lf 136901614297269) (lf 918839882200645672) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101272265) (lf 1004423672310235144) (lf 15101272265) (lf 15101272265)) (node (lf 16846250203) (lf 7969903243938975268876) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 981890282822516800) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559225) (lf 131954818023468) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 13556768842) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 9003056024455457079316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3195219) (lf 134155183489116) (lf 10134560903)) (node (lf 129204361715851) (lf 1008911879311458320) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634004080183119200394) (lf 1008923976489680950) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 1044946171204460618) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 963859940119330832) (lf 909830484191166524) (lf 13892722831)) (node (lf 134702591025331) (lf 1008918477186629660) (lf 134702591025331) (lf 134702591025331)) (node (lf 51132995625029) (lf 8043744299713359953998) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 7748299120674179547148) (lf 16577880279) (lf 16577880279))) (node (node (lf 14564139159) (lf 810743601377476654) (lf 14564139159) (lf 14564139159)) (node (lf 103916399583387) (lf 1080976068271767592) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410684874907) (lf 1004413776973873164) (lf 120410684874907) (lf 120410684874907)) (node (lf 1810621) (lf 97866467393556) (lf 1810621) (lf 1810621))) (node (node (lf 221199) (lf 131954818703472) (lf 221199) (lf 221199)) (node (lf 11953868503918561476612) (lf 1117012562409111596) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876069) (lf 16376127604) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 103365502009386) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 7969822195638356869162) (lf 110510650499207)) (node (lf 11745452175) (lf 1008923973939544080) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 123158725656640) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657395039200723048) (lf 1044953873624399960) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 88520417976457) (lf 864780749122306076) (lf 9002902928456405270596) (lf 88520417976457)) (node (lf 31339772796951) (lf 105557411594280) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 1117015867520909402) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 134149814779916) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972878685320413320) (lf 109963243708468) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 33539064504349) (lf 109962840096812) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890977997) (lf 1004410478975811604) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056415) (lf 9002812830075578630164) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 1080977173353726030) (lf 1826959) (lf 1826959)) (node (lf 127007486189767) (lf 6863008549512073887796) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 972870984376451114) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 127555295051826) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 111063828348996) (lf 1335431)) (node (lf 1400995) (lf 136354475827320) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 1117002670831239220) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835899593) (lf 990895278490615868) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3375481) (lf 7748515317645549535288) (lf 1155085)) (node (lf 92487031319406406334308386) (lf 783712102706954268) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071978770998050958) (lf 123159128375374) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 103363220307976) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 112161125400616) (lf 8117540278809540624454) (lf 1220629)) (node (lf 31339772813353) (lf 123157382332456) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248486510676) (lf 1004393985495842824) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445854497302812229816) (lf 8117414146134136815628) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85835946946058649289785356) (lf 107214866645050) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 123157785034796) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 14966734898) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952545) (lf 972858889278717972) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 14093533264) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1080943082922639376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 864791189650931766) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 1004421477447696454) (lf 16040943787) (lf 16040943787))) (node (node (lf 7526974222789667537028) (lf 89619861700624) (lf 9002983986652628320312) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 864776895999770652) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 963882476215369804) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114357) (lf 7748479262460251439112) (lf 16712114357) (lf 16712114357))) (node (node (lf 1499287) (lf 112163272884268) (lf 1099005860212703312) (lf 1499287)) (node (lf 12953526453) (lf 112163608428584) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 1004384090159480844) (lf 1794139) (lf 1794139)) (node (lf 16846332093) (lf 945832893065330700) (lf 16846332093) (lf 16846332093))) (node (node (lf 121506572181645) (lf 1080971125838446656) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248559289) (lf 963882476215304236) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 14094426194) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 103365233573926) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 7453250308979743342630) (lf 13355835527)) (node (lf 1053937981793255562) (lf 123158725263376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388921925) (lf 864793388674187322) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194347) (lf 120959097602128) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 123158389719056) (lf 972880879511273532) (lf 13892706439)) (node (lf 103916265447573) (lf 1008919576698273820) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 1117015866715603022) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 91268860657676) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416360585) (lf 109964250431534) (lf 12416360585) (lf 12416360585)) (node (lf 138001260109979) (lf 15033073704) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 972854491702034444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 111060607123476) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 981896882039767116) (lf 1319063) (lf 1319063)) (node (lf 112713432342661) (lf 900818893197967406) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908965) (lf 1004403883113906214) (lf 1908965) (lf 1908965)) (node (lf 3473695) (lf 120957688315946) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13490069641) (lf 3342691) (lf 846774591849726002) (lf 13490069641)) (node (lf 16040452239) (lf 85764860084252) (lf 16040452239) (lf 16040452239)) (node (lf 14832738501) (lf 9150503900445091135552) (lf 14832738501) (lf 14832738501)) (node (lf 1657395039200673872) (lf 1044956066809110620) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 720655664502898824) (lf 927848736091652124) (lf 8117477227315245695044) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 5637505064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 105013293342740) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554745) (lf 7969795157547918180364) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107389979) (lf 123157383241780) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 837768490630152236) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733389981) (lf 1004413777510744084) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023615) (lf 7748461254658811691028) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 119859854393428) (lf 4362346513) (lf 4362346513)) (node (lf 127007083520135) (lf 819754093865517108) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 1004410480989077554) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 108863999754296) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 127555697705016) (lf 155653)) (node (lf 1319057) (lf 123159664943190) (lf 1319057) (lf 1319057)) (node (lf 7896134315035445444742) (lf 837768492375031860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 1004410481391730744) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5033517067) (lf 3285391) (lf 7231970454783723536440) (lf 5033517067)) (node (lf 16174817455) (lf 123155771621404) (lf 16174817455) (lf 16174817455)) (node (lf 1695823) (lf 1008926176184057920) (lf 1695823) (lf 1695823)) (node (lf 1974505) (lf 7453115184498247565320) (lf 1974505) (lf 1974505))) (node (node (lf 5570453523) (lf 123158389817372) (lf 1044942872669454404) (lf 5570453523)) (node (lf 135802102669479) (lf 109962840096808) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 107764958093380) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283609) (lf 7748461250260765179916) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627475) (lf 927841589735833654) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665309) (lf 98961684070444) (lf 103916399665309) (lf 103916399665309)) (node (lf 14832738461) (lf 1004421474092253204) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 7231970434992514236436) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3522881) (lf 127556503011396) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 7526974222785304559632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 963869282075836468) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425608) (lf 945863680263340100) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 7969885253729721565240) (lf 81000833945388945089052676)) (node (lf 133602945179827) (lf 810733700471226396) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434513) (lf 136352864600148) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 115457848393736) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 131954482479144) (lf 1098989367538090058) (lf 10537312403)) (node (lf 35737953542185) (lf 123157516566568) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509769) (lf 909801897895477256) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255135803) (lf 7969876222341210996748) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 1116994973108994106) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 1116998268757737516) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 13154902084) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 8117513229723985657876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 882786900221427845) (lf 3260747) (lf 118761349382226) (lf 882786900221427845)) (node (lf 10920940896786378440712) (lf 79170474704912) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129207314784459) (lf 123158725574710) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175161549) (lf 122609103142986) (lf 16175161549) (lf 16175161549))) (node (node (lf 1171471) (lf 109962102702096) (lf 882808886426894396) (lf 1171471)) (node (lf 33538930286613) (lf 981894680399265820) (lf 33538930286613) (lf 33538930286613)) (node (lf 1089988771729391762) (lf 1008926176989364300) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 945830694042075144) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 117658683621420) (lf 9003002018643323879512) (lf 14429642887)) (node (lf 1531963) (lf 131954818023464) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 765688908842614796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248985277) (lf 8117513225325939146764) (lf 17248985277) (lf 17248985277))) (node (node (lf 8117414157133615939732) (lf 13423108180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 1117005965339246636) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 14967046232) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 115459861659686) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3227993) (lf 7969876236634862157862) (lf 1122313)) (node (lf 164930771066892) (lf 927820693713305616) (lf 164930771066892) (lf 164930771066892)) (node (lf 51132458688525) (lf 123158725607482) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943791) (lf 1004421478253002834) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 107212853051420) (lf 8560235109484052758588) (lf 44531361882121)) (node (lf 1098981675520925874) (lf 1008926173768138780) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327403610181) (lf 1117012562409111636) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077785) (lf 107761535320076) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139169) (lf 123156980588590) (lf 14564139169) (lf 14564139169)) (node (lf 9224227824150619963546) (lf 1117010363385823272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294605) (lf 9932890132) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105595) (lf 127553281785876) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 1117004870861127756) (lf 1269903) (lf 1269903)) (node (lf 1026932878448541828) (lf 109962840408110) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 972868785353195558) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 107764085456946) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 111063291478076) (lf 1106053)) (node (lf 15100813457) (lf 123159933378650) (lf 15100813457) (lf 15100813457)) (node (lf 119310502125765) (lf 1008911881727377460) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196222757368004648) (lf 1004418177973239864) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624254603) (lf 3506545) (lf 7748479288848530505784) (lf 13624254603)) (node (lf 16107700398) (lf 810733698323677212) (lf 16107700398) (lf 16107700398)) (node (lf 100949364644900102929432590) (lf 981896882375311436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 7231790284410349322248) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 95668450738216) (lf 8560235113882099269700) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 864790088797028392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1004379691844468744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 9002839847275296391180) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373275) (lf 123158390030390) (lf 14698373275) (lf 14698373275)) (node (lf 12953559221) (lf 864791188308672556) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 1099000914557960212) (lf 778327) (lf 778327)) (node (lf 2105593) (lf 9002857866071852417044) (lf 2105593) (lf 2105593)))) (node (node (node (lf 872488965) (lf 3260741) (lf 120959567364166) (lf 872488965)) (node (lf 127005875364007) (lf 9150287701274697891856) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1008923976355463220) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 990899676537126980) (lf 7449960523) (lf 7449960523))) (node (node (lf 112709673787531) (lf 3408255) (lf 972878680488017976) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 7084387479601361141788) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396716465226540220432) (lf 123159933681754) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13724918087124272185396) (lf 134149546344456) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 12147990677) (lf 98966985670700) (lf 972892974139195472) (lf 12147990677)) (node (lf 11511308765289750364200) (lf 123157785034792) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14564384969) (lf 972852292678778888) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 9002902897670079692812) (lf 2056379) (lf 2056379))) (node (node (lf 88521223348365) (lf 918841539252813888) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 117661166649388) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 13288333382) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 8560262109091584475156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 127557845188696) (lf 4764917767)) (node (lf 90068884532266470469812234) (lf 7527082309176361648144) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314768011) (lf 1008919578443104310) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974477) (lf 1004421477716131914) (lf 1974477) (lf 1974477))) (node (node (lf 9731956875) (lf 927831143100301328) (lf 9002893916859104002108) (lf 9731956875)) (node (lf 11363716799950966136852) (lf 918820091528314908) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 48933972369477) (lf 981897974504915022) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 81373255860236) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860629) (lf 15033983020) (lf 14563860629) (lf 14563860629)) (node (lf 103916399648939) (lf 963882476215304232) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 1004410478438940684) (lf 138003542139083) (lf 138003542139083)) (node (lf 2007261) (lf 9003001976861882023948) (lf 2007261) (lf 2007261))) (node (node (lf 270363) (lf 15034024099) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 123159664312364) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 15570821224) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 134151559610406) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188972292932182022) (lf 3539291) (lf 9002956955159259398182) (lf 1188972292932182022)) (node (lf 11142328850567594852366) (lf 963849490866536464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132458639373) (lf 1008923976758116410) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855513644349823500462) (lf 1099000918718709842) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79724190736521) (lf 819744752848519196) (lf 9002983988851651575868) (lf 79724190736521)) (node (lf 1098981675520925844) (lf 98959536521256) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51132995510293) (lf 1080987070233444438) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 118756651761676) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 972878685320429716) (lf 1116988376039227438) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738222026797) (lf 136354475212840) (lf 35738222026797) (lf 35738222026797)) (node (lf 1567303803656110156) (lf 846758100181942292) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 2105535) (lf 7969741118750436147220) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 981897981551394894) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 123156979941422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 882798991828877354) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 115460666966066) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 120958896275516) (lf 1597573)) (node (lf 352291) (lf 131956429054064) (lf 352291) (lf 352291)) (node (lf 119310502125705) (lf 963880283500363828) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404873) (lf 1098983324787834936) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624369291) (lf 3277173) (lf 9002857885863061717048) (lf 13624369291)) (node (lf 16107700368) (lf 85767544471580) (lf 16107700368) (lf 16107700368)) (node (lf 131405532684431) (lf 113263120121934) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 93467615510536) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 105564055535656) (lf 9002983993249698086980) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 98961684070440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 12818907144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 846753701128798220) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129237020685) (lf 109964250529850) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 864793387331960876) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 11409285162) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 8117450179329202356244) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 120959835799626) (lf 4630618117)) (node (lf 1035927981531652258) (lf 918813493921382416) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385855918146) (lf 837769591886659638) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925323) (lf 1004413780866187334) (lf 1925323) (lf 1925323))) (node (node (lf 112710479126669) (lf 734172510832263184) (lf 7969939296925250109496) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 9150422815860589019164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438002440724053245970) (lf 927853679062138956) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114419) (lf 828737103596027912) (lf 16712114419) (lf 16712114419))) (node (node (lf 5838921751) (lf 13423108140) (lf 1044953867785797712) (lf 5838921751)) (node (lf 12953526455) (lf 123158187737128) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 1044909887320743944) (lf 16711950553) (lf 16711950553)) (node (lf 16846250171) (lf 8117477196528920117260) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 981891934036115520) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559201) (lf 136352864600108) (lf 12953559201) (lf 12953559201)) (node (lf 1925349) (lf 14966931530) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 93469628776486) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3227987) (lf 134155988795496) (lf 11208302727)) (node (lf 129205167022219) (lf 918844284810657808) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634058123378647646346) (lf 1008926175512969270) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 1099000918181838922) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 981874338628845584) (lf 7748542341442337062972) (lf 11745222795)) (node (lf 103915996995733) (lf 8855355975473992138780) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327672045651) (lf 1008923978100293710) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 7969660049559096819724) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805747849) (lf 819750800632234030) (lf 10805747849) (lf 10805747849)) (node (lf 138001394393259) (lf 1117004865827602472) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855771) (lf 122604942393356) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058959936684220) (lf 101165002326036) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 778267) (lf 136352865214584) (lf 778267) (lf 778267)) (node (lf 11953940561512599404548) (lf 131956428636204) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852597349) (lf 16375513183) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 111062083518506) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13490004103) (lf 3514795) (lf 972870983906623530) (lf 13490004103)) (node (lf 16040452267) (lf 1008926172962832400) (lf 16040452267) (lf 16040452267)) (node (lf 14832738507) (lf 1117002671636545600) (lf 14832738507) (lf 14832738507)) (node (lf 1657386792662138960) (lf 1044953867785855064) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731940489) (lf 878307490923020316) (lf 909834882237677636) (lf 9731940489)) (node (lf 30239992635415) (lf 13422133288) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 1117024664016584816) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955257345633878072) (lf 6789149493632830849036) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 109964250480692) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 123156979630124) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305051) (lf 891794096455729172) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 6936804515414115024916) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 1117005968225271886) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 7084369478396991160372) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 990885382885965866) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 134152364916786) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 13153992772) (lf 1597575)) (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 7600977391653600460852) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 891820484734795844) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 24740957921293) (lf 3449251) (lf 7969876246530466807864) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 6862999529118679597084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998018190) (lf 117661166649428) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 107761266884616) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801187861) (lf 10939433000) (lf 945866977925791818) (lf 46732801187861)) (node (lf 66524279136309) (lf 1080962874132037672) (lf 66524279136309) (lf 66524279136309)) (node (lf 189121973370964) (lf 1004403881100640264) (lf 189121973370964) (lf 189121973370964)) (node (lf 9187586568371679461560) (lf 7305793435686459179020) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85837127663781805736280084) (lf 981886984287633466) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 1116994970222805036) (lf 516143) (lf 516143)) (node (lf 1013431976714764448) (lf 12819300408) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952513) (lf 990873288056635412) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 14496235600) (lf 13221568645)) (node (lf 31338833174537) (lf 1116971880478474256) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 1008911881861595190) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 990900776048754758) (lf 16846250187) (lf 16846250187))) (node (node (lf 918813498284261508) (lf 783715955024183312) (lf 9003002001051137835064) (lf 918813498284261508)) (node (lf 64325255864371) (lf 1008911880116764700) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953375891) (lf 981896874993287244) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205941) (lf 7748515291257270468616) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1761431) (lf 113260637044780) (lf 8117540285406610391122) (lf 1761431)) (node (lf 136902151184565) (lf 113263120072744) (lf 136902151184565) (lf 136902151184565)) (node (lf 51133398278219) (lf 12818939916) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056413) (lf 990868890010124300) (lf 2056413) (lf 2056413))) (node (node (lf 121508719730837) (lf 112163609141324) (lf 121508719730837) (lf 121508719730837)) (node (lf 9445602264933595545760) (lf 123158993141804) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925351) (lf 14093639762) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 107763280150566) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 6789203551122010554406) (lf 11208417415)) (node (lf 1053944578863022218) (lf 1117002668415320080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132727140427) (lf 1008911882130030650) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194343) (lf 122610311200848) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 1080971122617221136) (lf 990895278289190972) (lf 13892968591)) (node (lf 134702859493557) (lf 981870486714220572) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135158293) (lf 981902372551442516) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 93467883945996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563844233) (lf 918829992434565166) (lf 14563844233) (lf 14563844233)) (node (lf 138001260044443) (lf 131948912214056) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675162) (lf 1004421473555382284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 9932767252) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 123158993854540) (lf 1319055) (lf 1319055)) (node (lf 1026932878649893058) (lf 7527082325669036064814) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443580645) (lf 882796792805621798) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 127554758180906) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900799099506311300) (lf 3178857) (lf 7748479285549995622450) (lf 900799099506311300)) (node (lf 131403384971407) (lf 810733698323644444) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 1008919579114192960) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194345) (lf 1099000919389798492) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 107212853379100) (lf 8560199085085080240196) (lf 1204243)) (node (lf 101717107957927) (lf 117653515894824) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 1564767) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 6936804511016068513804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537361555) (lf 123158390014004) (lf 10537361555) (lf 10537361555)) (node (lf 33538661785629) (lf 864790088797028396) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853149) (lf 122605479264276) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 7969822183543728963604) (lf 1958111) (lf 1958111))) (node (node (lf 1319069) (lf 15033720916) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 7896026217641687826484) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1004411580500721714) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 111063023042616) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 134152767569976) (lf 548869)) (node (lf 1581217) (lf 123159665205334) (lf 1581217) (lf 1581217)) (node (lf 8486430125394151096454) (lf 1008908583192444980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 1004411580903374904) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9597722763) (lf 3375473) (lf 7305757431078695960632) (lf 9597722763)) (node (lf 16174669969) (lf 1080949679992406044) (lf 16174669969) (lf 16174669969)) (node (lf 44535523139655) (lf 1080987068757049408) (lf 44535523139655) (lf 44535523139655)) (node (lf 2105585) (lf 630578719991365640) (lf 2105585) (lf 2105585))) (node (node (lf 10134659219) (lf 1080971123422527516) (lf 1098986069003206724) (lf 10134659219)) (node (lf 135802102669463) (lf 1116988373152940072) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 115461539487826) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 7969822179145682452492) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111123) (lf 100066497560630) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 981883680853491756) (lf 12685107381) (lf 12685107381)) (node (lf 1008927827197264028) (lf 990873288258060308) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658034801) (lf 846758099175309332) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597587) (lf 3547567) (lf 134153572876356) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 702640712344371216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262138234951729288) (lf 981883680853753908) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621465800) (lf 1004418178778546244) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 909828285167910968) (lf 81000834017446539126980612)) (node (lf 102816485367955) (lf 1008905283046899740) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843418129) (lf 981902379933450326) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528305913909) (lf 118756383326216) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147925139) (lf 136350381572136) (lf 8117513259410799607882) (lf 12147925139)) (node (lf 66524816023605) (lf 1116992771199516712) (lf 66524816023605) (lf 66524816023605)) (node (lf 136904298930391) (lf 1004413776705437704) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056435) (lf 8117450174931155845132) (lf 2056435) (lf 2056435))) (node (node (lf 103914386186381) (lf 109964049014848) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 112163608428588) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 13154115652) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 8560235087493820203028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3359055) (lf 120960372670546) (lf 1105927)) (node (lf 1400875) (lf 123154966347792) (lf 1400875) (lf 1400875)) (node (lf 120410282221707) (lf 1117002670965456950) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925325) (lf 945866978798223434) (lf 1925325) (lf 1925325))) (node (node (lf 3154255887) (lf 109964250185744) (lf 7748515319844572790844) (lf 3154255887)) (node (lf 64325524332597) (lf 123158725361692) (lf 64325524332597) (lf 64325524332597)) (node (lf 1089990970752647314) (lf 1080987069562355788) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 990866690986868744) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 119857706909740) (lf 9003056061838852423768) (lf 14429905047)) (node (lf 33539064487979) (lf 136352864600104) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 1004403881369075724) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105565) (lf 9002956940865608237068) (lf 2105565) (lf 2105565))) (node (node (lf 8117414157133615939724) (lf 13423370324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1614019) (lf 119852807913516) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 14765514844) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 118758396592166) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188959098322862084) (lf 3277145) (lf 9002893904764476096550) (lf 1188959098322862084)) (node (lf 1433647) (lf 7896134284241535614992) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 1008919578711539770) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911055) (lf 990907373118521426) (lf 16040911055) (lf 16040911055))) (node (node (lf 44532435656717) (lf 783715955829489692) (lf 9002956967253887303740) (lf 44532435656717)) (node (lf 9002857885867424759956) (lf 1080987066341130268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 131956428636244) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077753) (lf 108861046964236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139145) (lf 123158389964846) (lf 14564139145) (lf 14564139145)) (node (lf 9224227823600260169882) (lf 123159932780584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294557) (lf 14966489108) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 134150351650836) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 113262784577614) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 123158725509166) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1004421475300212774) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 108863597101106) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 12617121852) (lf 1138821)) (node (lf 15101075617) (lf 123159933640794) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147973) (lf 918844287226576948) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044840) (lf 972882535221231672) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476787339) (lf 3539313) (lf 7969840217733447778360) (lf 11476787339)) (node (lf 16107552912) (lf 837755296490553372) (lf 16107552912) (lf 16107552912)) (node (lf 131405532717255) (lf 123158994157644) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 7748299118475156291592) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 98966985670696) (lf 9002956971651933814852) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 109963242799144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 666607518017028104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 7231970430594467725324) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8043618171440365453450) (lf 1116992774085738550) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 109963377033260) (lf 12953559197) (lf 12953559197)) (node (lf 778319) (lf 12819152934) (lf 778319) (lf 778319)) (node (lf 2105585) (lf 7453367392674450538516) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 13556645962) (lf 1409359877)) (node (lf 127005338427527) (lf 79167790317584) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033081294923) (lf 1008926175378751540) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 1044942872669577284) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479093899) (lf 3473791) (lf 990893079265935416) (lf 112710479093899)) (node (lf 8929061901273753084066) (lf 900822190524940316) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728595) (lf 131956429357168) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 6789149491433807593480) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12147925125) (lf 100066497314860) (lf 990907372917112912) (lf 12147925125)) (node (lf 106115288719541) (lf 1116994970222805032) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885015) (lf 1004421473286946824) (lf 16711885015) (lf 16711885015)) (node (lf 16846315739) (lf 909804095912099852) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 927847087293972544) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601568) (lf 119860189937708) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 14966898758) (lf 942187) (lf 942187)) (node (lf 3482023) (lf 9002983966861419020308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 134154915053656) (lf 4765048839)) (node (lf 102816082649227) (lf 1008905282241593360) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478226456770) (lf 123157516812342) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1876173) (lf 990902975072010314) (lf 1876173) (lf 1876173))) (node (node (lf 9731956871) (lf 89619862028304) (lf 7453376421863937851452) (lf 9731956871)) (node (lf 103916265447603) (lf 7896125283639350624284) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327403610195) (lf 123159127425102) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130775) (lf 6789068428839538032652) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416376969) (lf 136350381572140) (lf 12416376969) (lf 12416376969)) (node (lf 103916399648923) (lf 981896874993221672) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 891789698409218060) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007229) (lf 91269397528596) (lf 2007229) (lf 2007229))) (node (node (lf 270351) (lf 15034024131) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 1117010363385823276) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 15570108511) (lf 1597603) (lf 1597603)) (node (lf 3326229) (lf 97867943788586) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188972292932182020) (lf 3244381) (lf 8117540261217354580006) (lf 1188972292932182020)) (node (lf 11142328850567594819598) (lf 123154966675472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793849541) (lf 918844288031883328) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 990910671653404760) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 878301993364799516) (lf 9003002003250161090620) (lf 9731956877)) (node (lf 1499191) (lf 100059182366760) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 1117015867252473942) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 120955675049996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972878684649324680) (lf 819754099167117364) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738222026781) (lf 1117024657037197352) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839352759550854397980) (lf 1004406080929234964) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056439) (lf 9002758786880050085908) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 123159128072270) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 1008923975952810030) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1004410480452206634) (lf 16040927463) (lf 16040927463)) (node (lf 3457325) (lf 118759201898546) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 127555966140476) (lf 1138823)) (node (lf 417827) (lf 131956429316208) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 123158725558324) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 882808887433527356) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624500363) (lf 3309941) (lf 7453367412465659838520) (lf 13624500363)) (node (lf 1466419) (lf 123155771654172) (lf 1466419) (lf 1466419)) (node (lf 1071978770998051014) (lf 963883583377424462) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 97865662087176) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 13423108136) (lf 9003002007648207601732) (lf 14161436819)) (node (lf 1515577) (lf 963869282075574312) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9127583752) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 7748479264659274694668) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51131384569877) (lf 918836589504331834) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 109963645501484) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 14966669354) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 9002893894868871446548) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 127556905664586) (lf 4630683653)) (node (lf 1035923583015338118) (lf 79170474672144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 900825490804703286) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925291) (lf 1004418178912763974) (lf 1925291) (lf 1925291))) (node (node (lf 112710479093893) (lf 878287698908119056) (lf 8560235107285029503032) (lf 112710479093893)) (node (lf 1482805) (lf 900825489059872796) (lf 1482805) (lf 1482805)) (node (lf 102158438020455122562727954) (lf 8043708269816829296716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662517) (lf 7969822176946659196936) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237139) (lf 13423370284) (lf 1098997064119550032) (lf 1237139)) (node (lf 136902151184567) (lf 1080969471201902632) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 1099000913752653832) (lf 16711885001) (lf 16711885001)) (node (lf 16846119099) (lf 8560199054298754662412) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719763613) (lf 123158188548160) (lf 121508719763613) (lf 121508719763613)) (node (lf 17248559293) (lf 927853678659469356) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 1564752) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 97867675353126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3277139) (lf 7231889380094826070054) (lf 13355786375)) (node (lf 837765199679471754) (lf 109960827142160) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 1117015865104990262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 122609640030288) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 981891930814890000) (lf 7969903270327254335548) (lf 13892706443)) (node (lf 134702859460787) (lf 9150503880653881835548) (lf 134702859460787) (lf 134702859460787)) (node (lf 51132995624981) (lf 1008926177123582030) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 8117234002149041668108) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458901) (lf 837765199141748782) (lf 12416458901) (lf 12416458901)) (node (lf 102816351084699) (lf 123159127375912) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407790235) (lf 945832893937762316) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056891) (lf 103364025614356) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 927853686511222860) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 136354475212844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 16376389748) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 11409162282) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907717) (lf 3162467) (lf 8117540263416377835562) (lf 9731907717)) (node (lf 11745419407) (lf 1080987065535823888) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849485) (lf 918839882737614912) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657395039200723024) (lf 1098997069152944216) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10805715085) (lf 109964250284060) (lf 7748542345840383574084) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 112155286667304) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 105012756471820) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 6936741460621285212172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 107214463991860) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 1116988373152940076) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890977949) (lf 1004411578487455764) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 7231952420594004721684) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 1117005970372755534) (lf 2214830097) (lf 2214830097)) (node (lf 127008023060679) (lf 900819993112264756) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 846774592856358962) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 103366441533496) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 115461874925636) (lf 1204363)) (node (lf 1368103) (lf 702640709391581200) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 918833285667848244) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063176) (lf 909834883244310596) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42333143965709) (lf 3473785) (lf 8117450199120411656248) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 7084360458003596869660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 119860189937748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 108860778528776) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046450943836164) (lf 119857706909736) (lf 972888576092667978) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 864791188308672552) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248486510676) (lf 846751503112175624) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445854497302006923448) (lf 7453367388276404027404) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736280076) (lf 123157785894970) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 109964048203820) (lf 1581247) (lf 1581247)) (node (lf 9445746397716005191840) (lf 14966784056) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 1044916484390387732) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 14764703824) (lf 10000375941)) (node (lf 57728185999399) (lf 810727101253910544) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416455883) (lf 9150449851752004452406) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 1004423676470984774) (lf 16846250155) (lf 16846250155))) (node (node (lf 918820095555379338) (lf 819744752043212816) (lf 9003056044246666379320) (lf 918820095555379338)) (node (lf 33538661834773) (lf 9150449837458353291292) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605361344659) (lf 123158993207372) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443547829) (lf 9002893888271801679880) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159251) (lf 113262784528428) (lf 9002984000946279481426) (lf 12282159251)) (node (lf 16711622837) (lf 13422460968) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978123) (lf 9396019212) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056381) (lf 1044912086343876620) (lf 2056381) (lf 2056381))) (node (node (lf 121508719730829) (lf 112163609403468) (lf 121508719730829) (lf 121508719730829)) (node (lf 565315) (lf 1080976068271767596) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 14966997074) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 108862791794726) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 828753596270444582) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 918813494458548240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 9150449853951027707962) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194319) (lf 127550328922192) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 1116999919636250640) (lf 1044938474622943292) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 123155771981852) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076869) (lf 123159664312404) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 97865930522636) (lf 2039929) (lf 2039929))) (node (node (lf 14564139157) (lf 918841538044854318) (lf 14564139157) (lf 14564139157)) (node (lf 7010609527555859234970) (lf 136347495596072) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 115458653700116) (lf 1007711) (lf 1007711))) (node (node (lf 1564833) (lf 123158994116684) (lf 1564833) (lf 1564833)) (node (lf 918844288368394372) (lf 810743596075876398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241477) (lf 1004410480183771174) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 134151828045866) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3211625) (lf 9002893911361545863218) (lf 1138699)) (node (lf 131403384938639) (lf 837755296490520604) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758931085) (lf 123158187900992) (lf 13758931085) (lf 13758931085)) (node (lf 1974511) (lf 1099005865245966440) (lf 1974511) (lf 1974511))) (node (node (lf 3422724115) (lf 963877533110681628) (lf 9002920942854914785348) (lf 3422724115)) (node (lf 101717107957911) (lf 119852807585832) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 105014769737770) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456441) (lf 7231952416195958210572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 837769597188259894) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187765) (lf 109963242799148) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101305037) (lf 945837291984273428) (lf 15101305037) (lf 15101305037)) (node (lf 1958079) (lf 8117396136133673811988) (lf 1958079) (lf 1958079))) (node (node (lf 10805813393) (lf 15033983060) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 1008906384169156660) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 1004413779524010034) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 12348686392) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p39863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a42728f909edb3db426e84d91f253db67d184f1221113161e684c49ed33da483284f11ed93da627484e51ed13dae9458f6b09e2418a945c4dd09b23da2944c13d20d906760fc836f02ee0672943c4dd2215443627884dd22194a160c580cd03e94a0e2ed86248fab209c3ea528182f61c942588542a4ff08140b4527d8e5a0d82925d24b203e3d6426b9022a4f714645b043e3807a0f8a93cc5950b2214e293bc5f50c49196e32e865b0ba149d61d1813b061949ce2fa8620a4e309c412c521d8ba2188406191ce973b3e5c88a84d1221d2afe7d8911709b6450255ac3bf006e048490e83d6898b1a842624a99973a2afc55a836d153141b62ca86d707ee144a833c595187e495c36b85129edf3dbc83684db20cd49be7c690e709b64332262c1170989317e1e586410ba12e7662f8ba506de2e72936c5c1003a08e2935c5910a6608243c8859e88fb010423e436387420d8a934c1d903c605a2933c4c709820504296851287cb11bc1f2526583c207bc0b45263a4a249860fe81e30389497e08684c6a4bb494c92b525ba4b6134c2659020a4b7411426f901ea4b30ad4014824f03120d9292bc055047149562c985950981494e2fe85f90f050a7610b829ca4a307f40b44c5f86ea0dec62f524f879a0434262524d8e5a0d8a925d24b1ebe134c7b1524b89da136c82351cf8f1e473a924c7930779491e1e684c4a48b17a4025860d00d61ede44088730f6d490e1028170a48304ec1894f2d9e5a3ce42438f40a47f08642fa8234a47b0e7c103838d077948ee063826ea47307fc1c4858524690d961d08364a46f0e843968364a46b06040e352338c82025c12e42298426012411452318bae1832917c6690cca174228fc4f50a3d0f4e1df83d28b471e6c2d1522d94aa2b0404e8ba6a45729e404e8ae8a453175c1eb50fb88d611a422f90faa44f1dbc3b2871ea44b04f4288522383b2078c0b5424d842a0214126482f90e620ba910c1d903c605c290fc8730f99487641887cf90321f3a61fc5ff187d486e08e819ca433176c2fa80c2a42f1dd43b8822f0501126e2c880d3093548561cf879f041e0ef2909c79f0b41484632b839d018e09b2907c46901ca2982906c7fd0f8d482e061878d0f0548261e485970b2a102a902c79f24091c4637f87110f05481e140809101ba114a3fec8a30ff948162c8820f0b45480e102817381a603ea0b7c16f03b605ca900c11709910be61cd82f8a3ff00c41ea806723fb1ecc41551fb80620f528fcc3c900b6037420542378432018413c8236a3ef0bf461f51f5811a11428f9c18302fe11428f8c59522da00a40be81f4a3df206c3f9c8ab0fe547b60ef81f101f51f4645387d0a3d7081c8f4c13d02e1461e8c3884681871ca439385d0817f02fc00780c2a3cf086411b51e5811a114a61fc219187d478e2ee870b0c4147860bc8544a3bf195c110826ea31b165c06e918ca3bb023422a51db8bb618d432851d9840a03ec0b5808d23af00fc8c78028a3ab04ec103833502e1474e392817b069147461d08735239f196c3c151cd8b260e8439b8782a3971a8408b82b083971a442e886cd0d8107260e481d90395472616184f101fe048a8e3c5ed009e0fba8e2c20501f5470e04985c30b8216f412f818500511ece45287b2a38300fc0dc8130a37f012c03547218e5a1e0a38ec7210ece1c728dec1bb018146ee3d18828a37313bc35851b7807203d405e51b583fa05b28d9c26701c219bc14751b1836603cc05c47a98f52225435851af8db6051c188483f907e228c41451ad802e003c03e51ab82aa05240fa51a98bb200dc27883d888fb11f41f246838d0619f43c151a789ba040409151a58db6051c28847cb910a1f2a8d1c6f70e061e0a8d0c04107c1467e37988071156226a8cec72b0ab9466e2c885a2a3331bf48cbc70f0f051eae1e587aa9127055c0a581f48f57190404b84528f4f17543d987b70f4e1eac44988810d5e16b43065195878e10641f151938e6a0d828c8c08b04e2096a8c7c109020e07d28c1c7fd114622423efd1830fbd4636335849aa317165c335849e87bf0f1c1ef5165843a0b648b2518982760cc40b447e58b2e126a3d6c7ad0fc920ee439883aa30f22ac4435185914620fa419c3c707c91e8e3d18832a307228c43e5175878e45d28c0c8351081203e09e81f4865b203c19648578f52215a003c007000245fe2f483eca2fb11ec1f2517b8c1a21fe3d3887e90031ea440048358f4e20d28bcc843113221528bbc3c707c545d62f283e4a2e7042c09847ff91461f7a3f4c7ff11321fa28b8c5eb0c1945be08681308f83222c3e0516d828205140144143828604fc014516b827204dc01451698e56060c2ae4c3f80c208e21d7c397075d1ebe3d788890ced2ce6047827304bd2c9e168810b05612c7e58f832706320c945934b1f963e30fc18d8b38963f0c741948b1ea2cf0dc462d516582161a5c158516383b6078c0e3516183fa04ec0b8515f82fe060c22a515b843200742e0823aa2b307740f281c6a2af455c8ad9158a2bb3ffc80782b91fd5456e8ad9018a2af455c16382b91fe9456e15e8fe2a2b33fdc8abd00705823f828aac4a11935454e02c805d03e94546679851919d545260209148a29f00fc098514d899a137c7d2514ba29645340168ecca29b3a2c8a5c02f00663a028a4c47307c9) (q (ReplayFast.packedGroup 6 0x4c6632c826ca62f080491a531582ee0dbc0cf53138eee0a02988c79b0b414c3e31b8258a61b17948bb480f8b2a203a985c1fb01424bda977c12b25dd4c2629491e8a60f01041ef52f58f164bd2982c7910afe4ada981c1e523394c060f581688a8b1c942178544a5ff050c18952fd8e6e158297dc13b06214be601f80baa5ef0ebc96280e8a5eb4b34979d2b90ced4bc60c6855ea5df049401452ed83ba07ac0b552eb8bea4ba602a91e6a5cf07ac0b652e5839a0d2a971c79b250130ce2f183dc9837306c61952e18306157a96fc65509154b762ff8408a5b7079407d4c1b8f22306a96cc07b01f54b5e21f855ea5ab01ec90152d384121682968c43f259f063439b855e8cf71ddc28946758cf61d6c33a52cd83f24b2e3c583aea59315dc2d052c78d221b02962c7c310454ad62c192b49837306c61952c3a31a0a3a960c11b02d54afe2ee8624a57b023406052bb8e56157a95cc825111d4ade10685a0a56b080c2d052b3a4b201f2958c8470f7d4abe32c826e8f8b17d492b467981d61f1433c52ad90ae20b2338c6550ce14a86231901ca50b07ac0b84c1b98364a0629992718412466a933c20323351f6e41787daa4bb023c04b87e4a4b3014402981f4a483176c310523b81d219dc3e2c7c5111d48a632f849ca433176495052138bb649ca903c3f10a2547fe06480eaa3f7045c35082b2a3c3003400c8130a3b30f2c8ec51cf843a496213fc3a504fd47261e69266a0cf086483351b1874649028c8c21924b945fe1df91fe973b0f2c90348b39eda2e72458c593250922be2c59280915b00c491448ab8e52473a453c21924e10f961e583e4914b0e7491d48a38b22484a44ec219243122661df91fa912b162c8f0488b878245fa43ac039236121ae01b91c8904f086c8c843b1872e0ec2136c39d04d910f61e1843c87d30f041f443ef87820fba17dc39b05f5089e1098226844b084c112426f873a09ba135c39d04d510e61e1843885ef0e6c17b42a1842e0a8214fc217053d0a6e10b829a875b0e5c1d643ab872e0eaa1d4c39707510f561df83d487a30efc1e843d9877e0f6225ac3c509690fae1e083ea87db0f041f644b3878a12ca25cc3c5097115162c585448917163c2454825904e20923e2c8270f89075e43a81d68fa721d43e9481990ea21aa3e1c8750f851ef640c87bc8f7320643dc48039032200a444c88b11111fe644587f88fdf222c3f747e791161f9a402c89d1009217644e885c90d3229c4344813914e204a3f6c8a70fd921de45588768f4b22ac3d248479156211a408c8ab1021201e4558806910b221444a4871910a21c2433c88510cd21be44c886e909f226442748439132210a3ddc8990f75218e4528862909b229442645b1914616c23d0c8a30f41214645188508ec722bc3b148a991661d8a43dc8ad0ec521e6458876290ef22a43b145b190ee16c23eec87b0b611f6e43c85b083af1f740eb47d98fb6075a3ebc7d903ad1e963eb81d680171e9400547a18f42002a955c04310650d261cc834886970e641a545438b16150a27bc58d09ed13e62c684f8891b163c2464437878610da21dc3c3087510d61e18434896f0f1425b514d89ce453294dc21b253545f61e3917ca523164c948527d874249f21f1c3c707c546762c9919c8b4716442d15249873e492292bc21924ad11f61e3847ca44b16549124c5f8436317a926c3a1249948e605a9238a4bf0f3492f523d867648f28fbc5ff23ed0936317824ca42f036490b51f3879647ca8fac3cb23e948063509200a3bb0f2c8ee51a9877e46a28e9c39923a547961e591e4a38f0f048e351a1878e4682947c5df2329464e1d09192a2d315f48b44281874a0a0224fc597093d095e10d825684b7086c12d4259843609628a4c3cb22910f861e383e08ab3164c2ac43dd878e0f7222bc3cb08ad11461e58450889f0f2c2274b27843a2c9a24cc5970931125e2cb8496893b165c24e430f87460c3a189c3a306250c561d1831489830f34260436787420d9a1b0c3a106c10d7e1d0835e8473086411c4235843208d211dc2190475097610d825c9673086c59c42ad843a0ab2158c21d056113261e684c889870f342614233843208ca204c3c9081114562ca85148a27165428945118b2a1442186c3a306190c461d18310856b087415a42af843a0aba159c21d0565097e10d825e88170f2420544078792101a201c3c9080510161e4840488a70f2c229445587961152263c3cd098d14362ca850c8a1f165428743bd873e0ef22cfc5910b3d15862c985608abb164c2ae455b8b26156a2afc5930abd457e1e5915e8b3b16442ce459b8b22166a2d0c5910b414a261e4928ea0c70ce4831526d8a5a4a2292ac3cd24a948ce10d92328b9f173c93651a58b2a46928e5c21d239546be1d191aea553010c8ba42378bfe08da439c03707ad1f3643987cd0241419e09e906702d54a9e406885f90ea217a404c89d1011460e8c1829ca54b06040e052a382b6057c21552a18d5e4a7e1eb929d905e225a7b7c0ff15693dae7b58f6ea53709cc047825aa533487c44b52978bfa17d438c517d8bc645f294ac2090a6605c2949c6430c921742948c18b233909fe3c1827f03e94a3e03085ff08154a3610e872d0e4e0ad2945c0d901aa00a21ebc3bf07ad41962e0801d23cd418e1d186d102760c427b6cf6d099e) (ReplayFast.packedGroup 6 0xe8c1d2915b04321784a3183d707aa134c230846d1b7636c469e8695021a18d4046803f0ba200a4023944aa8c700c4a2344319b9a220441794611ac621f421894558e9a374a218ce731b5617a41df8431115a511a218c7a3077e13642728dbb1b82503c6cc82170d1a16c4218889928a910c67398dab07460e94a31823b0b7e493c92f84f30a8e0fa42188db0a8c718ac023801707da121421884531b61518601b83d728bf13c42768dd328bb1d346e3545787420e8c55a80fd01fe0ad46cc544f8dbe39cc6d58dcd067e36749ef8d150062090c92253e58a8e13029f0d3eb0eda1dec6d293e5289e4f8438f85370a6a305aa2ac15d1a294f86a278da503da077c9ef945727c1513e9f58c1b0bc239cc6d28dcd289e36641d083a3074a51746b194571b3a1bac6e0815d0d8216fc2e2874f0476368400b945504be364aa2ec0ff156a136c36086951b754f966e6944f1b32374c9f28c1b0dca1b9c6e08d9d02be51729f2d44f1b32374c9f2945d9ac6516e2788f6ea8b31b9c60d545587420e8c1cf834718022fcc6018321084e14dc60d53eb9b4a0adca278d9928aa3674a2c8dd305864fac6b15459856e513c6cc94551b3a515c6b182bf28a5515e7398dab27be345402580311b9a17a40f6877b02be144c6e0874d1b8e137c1eb88290f460fbc27a93291b75515615e82b91ba6514e3a78da0a7d70e8c1cf93eaa8a30e841d183a50466006415a85bf0469513e1d083a3074a0abc15685bf003208eaa26c08b04bd512e2de85e723ca12141f654498102029aa23d3df1a2951161d083a50c82025c12f4e7f9b1e0e8c1d28e7f0b6608d2a21d4371b1d510600683e0a87f18bc21c543d801a20ca73fce7f1b1d50e62ea82c3287150ee42b8838a8731a343574e7f87460e94419800d046539de64d84a314b539ce1d183a51c2b17fc030823a9c27384c70a8e770dce39ca70ac6eb0dd239fa709ce0f1c261b9470a543787460e9491f54358c3a1c5aa19c1b90ea950c631a91dca85f178c419542d88220f8aa15c3a5073e0a2aa14c04322f9509e2ef92aaa84b17a41f454238a8e4772a10c4fb283f015c204541d810a18bc21d541b8832189a357c6e509d21abaa0cc5e508f9505e23f8832a82b07b40ef8168a82710641ee54118832177c1ee540f87420e8ca06c1170d420ad2a05c41d281300f41f051a18bbe10648d05407808220ca947c043251d50161d083a527f5500e1d083a5261d4a6609092990d5d50060dc8392a7ff1a5c15753fd8376453a953d2a7276d4fee0458256a7f3178c23d83dca7ef17a402583eea7eb17941f153f38bd248c29f8c4fb249d4fbe2f293ed88360f8a9f5d3e506854fa620e85df07c54f9e34a925ea7cb1db43bd93e38e32057c38b53e18e1a05aa9efc3a3074a4f7602a8232a5ef07ec97b48a9904a22a29edccaf1936129452d5127896210bc2b29126a6371a7c98d53d98f364ada9ebc20d0b454f560f18560a7a704f40b553d1816a4f3e0ff81c6a79b0124018806b279747f41e953c9831a1cdc2ae53c7819a033c01453c58f2e4eea9e1c17f02fa4f0603b807100514efe10493378f224cda962d2c50761228e10788a2a77b1b6418a53bb8406167a9dcc20d23354ede364813505f54ed60888028a3af022c10d91d69dab065c0cc8ed48ce3181c33853b3828e14529d8c6c50ddd4ebe0be81c08223045408881f4a75b071c91a817f04b9473e08991cea7574bec09d82d502d94ea619d8168a74f06041c281c0a74b29e42518cdaa7470e840c081f4a68b036c32f9344a74306041b2539f8a6645da9cec183088a157a9aec25b0cc64d7267accf514f2129466d539b8cd6037424e53998bb20f5494ed29d0d514df609a937ca72f0adc9c29156a7270d2c9c983aea72b0d2c9c9c81310394e4604593278c6e096a3f7c389264d1fae124836d04c61fac3f787f3104209b43ad83aea71b4e3453c538f830249329c6ccf5094e3322978c6970d81486e0bc856724352036223818d25e20d92314c1e525360d92313c6270b6618a217cc1350d92075c40682f88fb31f64074538b807202e29c4c049044d4e1e31f825ca70b042c1565383828e144a9c0c13d0a254dfe1e683cb0ab54dce124921126e60d2a9bec6c905f1111e223818b0abd4dee0fb809d24754de60c381f4a6ef1d943b4855f26eb07943f2537390261fd29b8c03f01714dbe09e92068a8705e42a1536d83ca157a9b5c87f105501ce0e49159038e01cc07d531184064c42039c03b00e64caa9b4c04122f94c761d0931ca4b300ec92c8028a6cf0fc424b5365882e05aa9b1d0ed1f1613c48645361841a1e442d0535f807a0f7a9aec6410fc94d6e2fd8408a5af1cac96b53598f364b4a9abc3f509314d5624080bea6a730fc21453518a6648129a7c13b02d94d360c68362a6971e4494053498b6a171436052f184b6095c32092f0a68f07f40e2534587ea12729a1c64d05294d061f88420a67f1774360533d8c9a02fa99dc56326731e4496953378afe168299ac47523194cce10185812621067e1d7819f26631f4c41152b58f224ad2997c13d0a294cb634d86dca3e302c48f8532b82fa05fc014530b86da4c2a994c695249d1f663e087d8909321a44245327830248da992c5e50d814c8e1f3848ca6431b4c3c1531f885e1964245531d8e620d8c98dc69b0f05))) (q (ReplayFast.packedGroup 6 0x358c5f58d9d05be374c456868d0bb20adc6d087750eda0d1c59781030d6222443fe829b04d206ec3aa42699b420d1c6ce8cfd000e0e841d2839f17c2316c558826903f20cfc17a4b2f868e1a348de829e915b139445647cd9b32077c0f3811b05d631a43e64b2988ee508a401c29f10061f723e6c7cd09da5172554caa9044229fa435c7890dde22841cac82507610bd6003839505ea08840eb882307420e7c5948b2f0f120ec23e6cda107420e7ca028d93068e1f34558837b18b51f361d08b98887716a46d280051b3a34f46cc915b0f9a16a46cc8da5000a36744358dbb020a1a3c69e915b07421e041cf94050726364c0dc81bf22d2358c6e3874f087650c46e98db1058614f4613486b9a7a50045e394011a7a456c43588970e9e374c34682c327d5487e41887cf023d21ae90f886b0e9e374a435c3a1073e21ac0c88392a80334f48ad87cd85b60b743e68d62a7d7176435847cd9ba61a342ec803701fe0adc35887cd112d456e9f58dbb22b60b6c16e8d6309e2374a9f5c4db099a358c456c15f1b81001669e88ad0009456e1d0839f22b6371c0df8392a2b713b45e3cd63007e06e48b748ad915a517c6b148ad862e366401f88ad1ba613642758dbb1b8e06ec8b7875305c922b600382f1115a36ec269945c915b00fca028d93000e087c0f68775074207c40f383a3079a043434a84c70e9a1d3c6e3855f1b42137c04683471b8225fc9f8815d00c600a2002cd99000e0bc469e80050bb2374ca028d93115a0d1ca2948ad87420e8c61a40059b3234f44568d63000a0e841cf82b7057250046d040059ac6001c178915b000a00240038bc71a2a08f49f583d6a2b7358c00382f122b6001c178868d053a46f63fe88910d612f1e18b876d07461dec5e3815d1ba61c6c6e086e918a1456e6e98bc787420e8c1cf8bfb187630d4170812d1b420dbc55548ad9b3203fc15d8ab48b530e841d1940f0b52369469e8dbb178e22b46e982d90d2e510c16b8d63056a367426d8011003e456c05c800701c203d468a8049047a511a8adc1df03ce31a63a681c497d750146c948ad9b4a16a469e8bc717d622b46b1803707420e8c15a80fd281e36ec26c82b718d211648d48dab90621f3c0904c69a81e36ec34585a91a7a2f1c15b8da509b22fac4568d6307420e8c15a801101fa007c01b8c691ce614ec25b88590f9e048c0c880c098d336ec26c8db118d220b48d4845b1b6d31a601b87cb02412faea078dbb09b21a2c15b83bf0b8a16dc8ad8d9318d210ec358889110a212dc29d91dd1b6218bc5f5443b88b2120423c8dc71b620214317853d096e45e421d4c69a81e36ec26c868b056e0014a278d6318d21ea63d4882c98d317142db8dbb09b21a2c15b83bf07b211643588891007e456c6c9877503ce2fac3178db1011a50c48de855c97d7001c10985b10bd637343428650978f503c1d083a3074a0ab49c282af0022007c2e2869704be364c6d58dbb1b4a358c26d83a10f020e941cf8393037e45a46e38e731b6214f46348beb04922f1a6d5cdd31b7636946b184db006e1a246d082cb0eea1db43aa86b10902225c060921f0322469a2d4c5a90bb236922d4d40f07420e8c6d28dd30d2e0ad415782d901fa36ec6b184db006e175c2d385a9000e084c1d083a30d2e0ad41578019056e373469e94051b2604843e38851096a12dc279853b1ce636c404287a10092013c68a8dab0be6105c20454638022007c05e5457802e02f2a26c5bf0b6e1892a21c3a107461a5c16982aea2b70e841d2944c9ce711e4a184d8f8bd2012c3058069094a0fb2445c04b07df121c1f640079b1e4f7c00383ef1a2a00b469e4007a2b60fbc003945708fe36921f7c3ef2886001c22c8d8f1ce60e841d183a5046608d402380170b7a097c6e68dab1b26369423f8d3d010211c46db8db1090e18bc4458881a30210e21f7d4431b9a0e946c783a3046a08cc2f385bf0032011c2eb800708b239cc9ef83d5105621fc41487a3073e36ac68a83ef09e6518c6ce94670cde182436f94650686358c15b8881248e136c6dd5467874a0e7c146546587460e7c36f834302be0b7c6e086e51ba5518e41887b9048601aaa30c695248d46562ee9194a86f1c240b840079b1e50dc003545780623452a2ac5c504bd513e07f81011b32503c6dd544780620f5c8fe8068a7e7090c01893eb90621ee40354e7f89820462003ce7f000e37342eb8da4a7c31aec38c40079b1e39fc003515ba7be363a640c5b30b7a1942456c3a1074610c608582b4800f4f847398da51b9a36ac003883d0f461ee441494611ac622b46e982df1b3a4f7c68a8031086122b66b18e731b560efc9ef8d15006222b48df84e5048637040af8d9c800f36949f580071ac632046e384ed11013206a2a80071ac636949f584f111030e8c1d282350b7e515a003d3e11b4a4faca278dcd000e39cc6d588811b8e32046ce874d1ba61b9c9f98243288d32067398da51b9a4f7c16f8dd302be370421384e50dca3292440ce731b56518c4408dd309d60f5c4168885190236741688d990d1a1ac2640c3a3073e1b9c9f98c81063e3142440d4631ce636ac16f915b1b3a20c43dc93df1a2a10c612191be800f39cc6d58dcd10fa22043d1882f28c2358c2188dc722b6374c27583d707a200d400384611a7a12146d8944b8c6a47928adce731b56) (q (ReplayFast.packedGroup 6 0x1354a59c59119d128a651494afa8de36fa514ca291b69529612093cca8f316542cb94789453038c5148dd6a88f121c6dc4a2981c6372c514944709a614f42c98c9f01c6372c514944709a614f42c994a50a6e3392a52cdd10dce51c60af8d9ea88f37447108e31288e1b9c0af8e04a88f38c4a378e2709aa14f4697c76b0ef21ed46974a299b96038c6e8876b0ef21c5c5148e211c6238ac37284e11a5e14f471fd46f1c4d34be2c98ce494531de4071876b0e2e372c6e885d7006a38fca3d88290f46375c51486e70dca3844a38815b1a5e0904024944701ca3962a38cdd128e239340ad8d2f17e6121c72c54718b2a165c6f392891c75397629e8ce29c7f13ac26f8e78945328a472a8e7909be51bc2c98e6d1adf14f46724bd18b2a164ca384a298b2213ac67447bb82160aca3dac15f0e31038e51487b51b961eeca36877317a235bc0718dbe9c6b16442c985671989038e26980e29adf1194a3685910b26389c29e8cc497a3026c24147bba8da026c7248e511c4211b426984830b2232fa3dad46d0b2216542cb8bd11c6a1ed47388e691cba1eec6b794991c7e13d42438cd49adf397404d81f30b2216540f0859301f634cc07294af14e91eee72e809b03e616442ca81e119be13d471f949901f6529469947b5a5521164a36809b1ba207cc2c881e10b2e52d472b87b5199e121c71b949901f6529469547b59cae020c04d81f30b2a07842cb8d6f090e38dc94494991bc603ec6958049048200b4072806929661ed42b387bb014935be2c881e103d2164c2cb8cd70ace35bc56d54b5a962132c6e254b38b22164c53a54b18a7a529e2c8859319c538d604d81f30b2216540f08e491c9a394472284cb19be13d471a949901f652946934bd1813651b40f9859103c24fbc07d94a71c9239146938bd101ca29bc2c88595295f12c453954a7813607cc0f093ef01f617940219177081a51b42cb94af1cd2397469994a71c7d52be04d81f303c24fbc07d85e5008645dc206946d0b22165c5e8853d2957395c6958e3701ca121c5354bd1a95616442c98bd0a957026c0f981e127de03ec2c88593295652b604e8a74a957026c0f0859103d2164c3a781c715c935be3a781c6945351b404d81f303c207a42c98d891af6070c6c0853d1ade2b7426984cb1ae636149f78d111afa03ec0728a289adf36240cc874f1add09a629e8268a9531a5c08582d9056551aea0c859103c207a42c992a928d5529e072848714d22992a52c0e514dd528e27a8cdea943013c2f683eca93f1a3c25a54178082178ca0b4ad98b26165c243853d15b152762ca85930986495400c85bf241129a62ca85930b2e299c2588a688faf21743eb54998b2a165ca4c549b88fe4aa2a4cc05708221012a4bc0e5090e29a2a4ac09b03c207a42c9811b032a070c29e84d715b9524e23183d8a9231a2c3d4548f8b0e1d4c0e0548da2fa0044261548b8b8a1322a44c5930b2e521e04b864108ad521634b82b2a90711bca3f548181ca289aa3fc5930b2e1144227800f0b6a20caa3ec5950b26519aa3dc46d07b14c660659318a8f31054a2e54778bc64aaaa3ac47528c9218e431882aa8e71e2c1d55471821a1322a37c5950b2651a2a36c69524a951ae0e08586a8d304342615467879a4802a32c5930b2e517e31a844ea8bb015c20254318f22499aa00c07b05294bc639b818d06c94b7603092dca5b70e1c926520d8f2a1c7a390c78f0e41469e07f868d05860484906829e9a274dac3054cbd8dd608fc3064c498222491a42cc1d925b51abe2ea86ae8f93013c11240a9807a02a475647c78be6101a2a0c5c504b9039e2438a648153039c0548459007a1a2c26e847108f604047508ea9032a14f425b885510de15ba054c0a901cf00f40218e8a81c712bc2b19430815300f4021802b001e0404978868b09ba345c6898cbd10b23a84041940128ba3a6c16591a70f8e1f2442887bb096a12dc2a08ea308be307c05480a505da0bac13080e301ce0c5c14b8e9505f218dc12e82a3189151763a98cbca8a714c42d15401807a32f40c99400a8871b9428d485989ba1a2c080863508aa14ec25b88590f9e469ca00c7531d35469e1658193234d32f601e8d1909ba003c2578ea9032a510c65e845522d250045664cbd9d5212bc750853d08ca32f4a27c72b0ab1510e75484af0c6618d475094318ab214f42328cbca84714f465e540188d63a8a9f5c6370ca14ece1389326a5e300f475651bd8cde19428adc6d70ba1374e31a84529b8f096c6ddc5bd23cd36c632084549b3309c48f34d938e561e0a6b1c16502a607d2634c1830ac130ee1c482b297e717a402583ec911717a44454beb85fa08e25ecc5eb27112f1e2f4860c965f04f428748ad8db64eca3e6c4030816015c21546ef85b24bc221dc01f01810bd63a6855e85371e241d681030ddd067e0fc819e84d3041434784b68207209445040058b5236646d28d3d000a10ec081829b1ac6368415f800707420e8c1d294051b260d1c5ec826917e50a6e2d48da51a7a001421d81031b4236746cc83a3073e0a6c0af8dc105ea1f3414c836b18751f366d2815f1b820bd46d083a1073e316c1bb8b9885eb00fc26684df1b76371c08681bb02610a6e1d0843b1b4216a46cc8da51a7a001408194051b260d1c1d18bf3000e0e945ec826984422c2a081cd990f9a) (ReplayFast.packedGroup 6 0x48e08f81f303c207a4091862d023629a425b87cf1b524fbc07d946b1a8236e468c80e50ea2070c51347cf823e505c6d4462d823e180c0268d6702be3814a0b8d46896f047ca36843303c207a408d8a69096e36a46df862d283236d46dc8dcb038a508c56c44b783c207a408d81c103e636a46d18d4127de064c68c80fb290236e2091c2431b524fbc68c411f823e47d473e84b70fba175c534803702020f5c41887cf1b4635041628122823f39f425b85d70c063504026803314d204041eb88310f9e047aa35c75128d547d673e84b70bae367c0af8d6714d200dc08083d710621f3c8fa811f8ea2047ca35cd41032a372a8facd9f02be359c01b85d714d20f5c41887cf1cfa1c3425b8d9123ea040401b8d411b464dac091c193024512de25b8e7ca88f52bc6b344b78c0608a401b84330bae29a41eb882910a2461408084b70b5f1d346e544b78b2639cc6da853d08c212dc2d79447086950e63a79422a3eb0b4c8fa54239b96065c6d1536b9b360afc6d151f58ee607a434b82fd23ea0ac415783b300324daa1e1c47b0785460e07f868d230650e29f1c3b306854dae119827106c934de2508b5694d329a469b8da909e2375a69bcd371cfb51b46df4d3794d2136c6d44a698bc629a49f6803d22fa39f2534c4330b2a164c9b5847d291a29a469584dd240234da534d48303e607846a08db51b7e03ec5348db8a6d74dac6e584d71b7d4e16238947ea6d751b46e584ef1bad39f69b5946d270a39f42748e70a70b13bc2718e78a6d74dac27184d71cc94dae73484d11ce146fe01791bea4cb52243b981e90b26165c1b286350566007c22b5231823648260f781e102d510ce2ca85970865480623d80e2a3eb0bf41a14e5d83724dc26c7c03901ea01f23efc1bb0b0d1f76301822889ef046c93242258ffe1ec210acd67045201346e88d411bae0bbc10a86372722099c4138d9105de17540af815b1b8a34643728241009218343ef822485df16542cb84f6842b164c7398db51b2e18bc10a85d528fa36fc34583c505a2042c3ee87ad23820b44085877303d20d949c282b305de0bf42df8d911b1e089c1208e089b1f011c02792091b5d08a66b3804d1ba2164ca378dbf1a8239cca4d874d1b6a36a46e585d708c2134c1e888290ffe21441348d9b295245946c782fd1b2217ac114877303d24e443a783649c17022c12d4229a2ca0bf46c882ef04ce08a4704c15b1a31363e6b39165295201346a0877303de07a43bc83130e9e0d9431b88269b13134c23094229b0b05742104d8182ce10826b7c5e3100701048bb462d8b26165c23991f48a4710348bb40a5820a1a3c401404d809a5224a3284711ace18b46cb80a528ca11c46e88da928ca11641f6882d10ce51d46e58d1902ba371426f815b0a4634463758d9e814b519423884591ba202943de883107da36a2052c0a50dc303946dc40a5a8ca164c2cb863508ae01fc23884591ba21654a2480a504c206443708db91b52368c1ea8d11105220c44158d9f0f461ee443f82431b1e01a46d78049251236426b5d36b246134be01692449a23164c2cb863508ae007c00782db026133e61d9934299cb121ca504a29a93236ba371c5eb0092090411243ed8bae0f52026cd67009a50a431686e328de36fc6e894290dc21d341f68dd7105a136434588850d521b9437394711b891ed60ad8d9e8dc750a46d446e18bae36a2316c0351b5116c631b825c87db16c41f68e4909b239522d8d49307b211a472244f78bd617a4219cd91251236ba1f6c46307a90f0e2c881e103d2164ca4740e38ea251aa026cdd10b2a165c07187b51b1235ec6c685d5145235cc01a84eb28f620c43dc8ce5009a35dc94494791ad23444024824100d501366c68d891ae613ac2ea803528f620a48c284650106145c0268437090e35f2026cd6f09d6175401a947b105a221441487a3078633e42ca85890b2614f429f8d81079a48046b582170d1a34bc37086e30b6218b4219887910be361427b84f9009a0fb26c2c5910b2a165c66a4d6f8b2a165c2f585e91ad24a246bb4d2f8d1a1aa2672cd8d1b1235cc2758dd10ed616443bc8d850e2e29663728ce8945336346e8876b0b221de45148d850e2e1b9472e4a299452360429e809b03e607842c98d7d19ca34bc6bb94991a2203ec52c4d2f8b26165c2438c9899cb35f404d81f303c2164c2cb840d083635dc68880fb292d28a61e38083078616542c992011ad6495426182170b7e16dc07e801927da48246888d771afa00b4243804b001620d45f947b581c6026c0f9859103c2165c6e58a2928de38247058ce50f6a103420d80fb2956038c6e58a291c12382c67287b51a5e13546b747b58ed61de43da92789adf398404d81f303c2103420d8e4301f634dc534c48701ca29a2697c0e31b96382429e8e0b1a5e3396a37876b0ef2164c38b8d6f27c614f42658ce4a7c716447368e5d89c233a26b7c5931cf2399426a8d6e9c17372c0718a291c1251bc7058e5c94b3039452c4e5d8b22164c9f18e791cda132c72e53e39ba21b9473284d52961382e36f946f013637440f985910b2a07842c985970a72057c0ae840d01f6382c7368d371cc2390c29e94969c17164c2cb86e71c1a382c70384d50a7a121c6664e099ba239549f194b50dce1b94704815f1c994f8e3b5877927c552d672a946f1c92)))) (q (q (ReplayFast.packedGroup 6 0x544aac4d0b31ef20b2c845558786e63162a7ac77f0efa043ca7a55858b86172433655838bee102aac0c697056155fe0698498a9c71e24a71557d819e018aabdc05d2abd55e62fb8402aaef08342cf55718b6655c2abac327188d440688f9101225a36248995573990e31f42508c78aa5b176ca9655718b6a19b25fec6c517f954f60fc83792a7a4cc40cd53b58efe1df43bb80630a2a0f349da555f8efe1dc43be87692abd55be4d488f706f225d2ab6c77f0efa55ae044808703e955a602d8406aacf18ec12d5565884a10ac296840aa9b7530ca6d5563812607d2ab0c52d2701557e929823aaa7745aca9d8028aabb0684060555b8b9a131aaacc1e30621555e0068017018155562c193d8aaa7217c41147ad8f5a1b8aaa8c6b72a9f1dc43b484810ea9553610e8314aa970de490d47cd8f9a1082aa4c53527ad551e49b89350ba155161b58af0aa8717bc31155418036101aa9fc40b084554f60fc8379075954ee0938168854b0cc415255398b7e1714336487b8b1e1514392887aa69b0aa49a65535aa6a2a341b78b7aaa6b0de41b58a8ea4ab0d8492a83628557062412d42178ee21ddc15595350629029610b80a4aa6f14c49dc553583c60d9aa99c5f7084954c610c821d061d21ee434887aaa5f17bc310552d8bde187aa95c6310ca139463338e50aa53005401180c09db31a9c08e809f1db1549e288850d028a101aa92c3cd07921432a91c21d079a1a842e84951929e25442e8494d929625342e8552182760ce492142a5854a4beaa8fc2cb209d1d661618fee8deb1a5436046f18dea1d64378551d8ed21ddc35e833f0e311476051851caa37060c0e1551984423daa3d9c5130f661432a8bc08f04b554569238560a63f1514424931eaa2715840f18514a5c315f49705511813e2a4aa87c01f0032037aa86c5250b45542e0a38314aa13083c99b44f9826a13e2a83c3370e3153fe7b294ff20a954168218f5d05863faaa81c37f056a0ba2a80cf3f0dce3d02a7fc2c31fe553f61c1838d056542ae25890aa8f670504263400b8f66002aa7dc55f0ab2061c92354f98aea157a17dc80905f553de0a2823aa9eb044c0fa4ad18b7616e456854f3831a061426354f1828e0c4a3e4c5ed0f91467e8cf93b6a0f70a6483d54e182265382112c2250dc553be08884c6a9db1c54313434d869a0ba2a75c05d047153a61a086269077022441d54e7a3f60c52a72c06123cd537602e94dca9c70eb408186f28a07017c2818408a9c30d3c15954df801a536241dc1a701711f8e3f1883b238d53761818238a9b7059c0a78512a9b302240d380c0a9af207c40493b6a9ab0d4c12e54d382160ac2a68c01f0171533e08884c8a3fb00c48fe47c7882e015c3e351fd80d247f444c54cd88ee4792a65c08b0179532601880490dc6089403454c7807202f2a62c1ff0381530e02b84069a27344c1ea54c1802e096a92ac09304b50f160be8118814b0f140524c49a8da312217cc58d05f1472692a91c8a7570cc49d5480d8e6e20328c8d3df23212e761d28b9ca97f1394a5b548d8bde523298ac113262951ee07a938a90e7175c43951838586460a390c3a10e414ea601a947aa73b081c9d4531f81964c7a2a2c17b0a89477e1ce91dea5930dec9664e358ad638d25ecc24117b1080e10192c88af715ec9ce52d78af24b5a984c209261152f60699228a47b1e4c91e51698b2645a2a5dc5d7113152e60208473257952de2ec83d6a96b151c22a54b1a31e04c2039c1ff00e552ae22180d709314e0e36d9382a4ef1774384841f24ed527e2f785f10f05526e34b82d30d8136662fa8d98a817177ca0545778aee4c42a4cc1830ab9525e3bb87710d46196aa4ac05f0809524e0f181db0385523e31c8456a91b18c42ed85d0a90717dc203548180b607d2a3fcf61057e3fbaa35c1ff019e07d29bcd25322a608e298ac1e903ce480698d82b2a3eb165c06981f49ce308641e485ff018539a62c68cee9ca3198c2e84e038b4207640ee855f0ee21f92246c0c9094a19542464d59812a153c22a4d3381160972695c78d0e2d22c610288b12782164c9bc4d278e5a0a8c1c3836303c60c32686c1ff016a05ca56cc20107792b468b581688247134427484e7024638c228ec1f92629047e346829c81ff0b0c6cd40e383c207a42c98603023e03fca36851d01c63574732804d023648040e18e71032a2b6456894651c992b4629e846515a12b66301804d1ce252542388e4c81c703fca368ad901c6480473440e3886603fc56c84f501c611ec56c8dca81c7038c2c885950b26165c6618cd519d610bca328e5095b310cc56c84cb09ea16442ca8cde95b3158c28e946d0b2207840f486031ab201340ca811b14d2070c56f451da82e03fe30182291b522b6428e80fe8fbb0b4c158451da8fa29a42eb803707ae20b443384331b7e13d428e40ff88662b646d48a690bae00dc1eb882910a2366c07f946d0fb92b6608f8dc48fbb36fc27a949e8c5b040407f8e02896f0cd40b64123a8da389a08fc123023e36a2091c7dd0c5a4fbc0918db914d210cc0f981e1282e03ec56c8487270a12dc6a94ad98b2e29940728d408f9f14dc360462da7de180c316804d1ace526c686462da8da4fbc69585e515b2010468687cf01c651fc3164ad990661f3ea0b847b08e23434316cd33292a349a25bc0e5146d) (q (ReplayFast.packedGroup 6 0x588607a8046ac3f023423c80c0808f19fc023561d841a05cab05d60b063e0cac62b5533aa663aa2b0dc5f904695846b0895caac332cc45a383211641585e3758b5eac2b0a8c93e4b2396aa2ccc1908b22ab8709d41464abd87221dc43b495c295672acc55e561385a60b7c91192daac234ae4adf560f81a203eab06cb3115ea0dec540560b99120c8c61e5609966a2c941908b6cac0f56dc56d43d989d60f62b02c33f0ca65472a1fc085287d57b626884e322813e9627484e1099e3e92af4c347151d2a565d08a9506de2e62adad2911ba5473e8e782ea808f48f402351b984160e349244047808e46e414655b19d02098474a55858bc654aaab6cef104823b6aa99d05104823f22a64d0471ec6137482951b981a247127efc5f92ada09e4105828c9f8345ac93f4f6f8bb241527a8cfdf09e23d42765d03704823f0275fcf771f0613647bd4ebd86560c8c5c640478cfe011a55ac10109b62ad274ec2ed05fa0baa749ce9d1d563a4c11f8e989d3b3a74121823d1f953a767dc824120093a46917828c912317e48f3488f8cd60a32417c5f904f2479a023d5b1111e1da43bb952b08fe011c21585ef2bd21882023d5b1111e3af407b80470bde14dc3104047aa5657b423f888f084a17dc1e480ef090211e405680b50c62038475f8267008e1adc2e8801b2ac9011e21285f70792116415b87690eee553c765952309f6560c023801b00be174418a8689105e0b6c38c88911d523aac74e8e931d5a3a6474b84eb0dce0bc462848919d2222447b785d722fd3dbe81386e71ff120be4178ea91d563a747458ead1d2e13bc2eb8f6e905f20bc748d055204a17648bf482f9d2245fc4178f59204e46e4811489191223a462eb85d5204d225e0189218912320bc35590271d223f32417c891112e1ffc41786e311323ef2765c387084a17dc3b885592aca1dfc3be801900be56d275fc6312a7219b4ac2948d2a653af62fc80f72ad93a4612094c89d1f3a3c27884db21713a3e85184dd21353a3675e8e8d1d1e13647484ebd9d7a13c426d8eca9d7b3afc26e8ebcabe7136c824443b802210eaad8c0f701de223cad882750cd658141c895f2ac0b193c2f185db0b66555cab256039d36405c1208fbaac033dac12095ffa0aa44347b255fda03e3d6426e9026abf70db463255f98bde57de2ed8622abeb146465455f38ee21da435f87550b7616e42db877f0efa1fbc05880ab037606a417581f5021e050c15a55f196762d142508b3cabdf4cbc29c55ed8cd656c2af5cc93065631baaedc36f2bb55746ae88c8eabd31aecaf1c33f0e3557865a3927b167d571e7ff8ea3047a3f0a75ad0b120be090475a55c58cc64774abf55bbabbe3a8aa8ecc73196232bca8e8ac6aaa3323c5d88c73195e2b1c8aa837b25e954760fc86072b754ed635d8d2a911f223c32795e101ee02b49da80b3260a54742e585cd2aa245acac982db02d554764e7951ca76b223c327867f247a0a343348623276a0cfcade551d939a48ba9dac67f01ee223c982923d051a09e405980ad01de14e409e951d139a4ed2a8ec6690a0619ac05980b50c9e03dc1e494830036006491795c5070e5542447c88f0cfe18c432885db01ee16ccab6951d0ed24ee4a0b95e10cd64794ae3488f8cfe194caf082830cd6223aaf0c67f2b6348f4146556d84f20a3411a838d065e4922a8ec67f2ada18c432885db2a3955b633f86310ca2176c35f941701ee1dc43b486532b6216843aa8539071a04f4146956d0cd6374c44795c7991e578cae895deab6319fc31886510bb61afc2db941701ee03bc04d877f0efa194c2b18753247a0a3413a866b299a223cad882ed05d60cc40a995ad03ea1fbc0ba95c719222e9c6378ac119261e1c1bd819eab8f5784af155b182be053409695b0911f2cc45a28b3d16762bd425095c7111e20949648b432bcf4ad454055199882322ca8c8be2abcb3f741208fb4abc73a8c750845b1d395786aef95e104823f0422d8fbcabc340dc22d9024abbf41041208fc2ab2745ac0b84c5d806e13c490c4c598d42564a55ecc5d15792e5e5cb8ab7173e0dd462c55dd8fe64c6262ecc5d06ea2e8a8f4c52d23d12e5eaee837b06de2e5aaeeca9306da2abaaedc177033d56360fc958cabb305a40b7813d0a71575e1c38364902b20543fc93188de31e2437883b0abab044426155d38026008406055d1a2aa32baae7cfa509b23e52ae6c4871385572e3c583b0ab931aec17655c78f1619daae2c6310efe1dc43be93c701f607d423c8481015a063c2ac84fb09764ed42fc85d0ab871d5416f81c8956756dc559836d152d570624080faab7f1e2c33955bd8ed21ddc9f055bb8f1619cc95c92caab73092483855b786f60dbc5cd55b5831e07d2155d27d05564932ad9c1db03d603eaad8c1692ada04bc06050d9a1b2119c22e90c2a1b3436422d90caab5f0f241e38422ab5b53d415a55ab856a0baaad4c5292335429e23190a6ab4f00640c7409983c607ac04c916a8de3040c37855a5885e3cbaad1d1fb115956860278226ab3f027c2b48f1aab3b1adc175480b8ff2202aacdc56510f556662518cd8ab2f040c9d855958a5205b289bd0b10dca42ca89ad0ad226e1b9c89a536f8a5a4dbaac9c117098d56460969250aab30a8caac8362ab1f0aa4171558d8d8e0c84a71558b83b21682a89c7710eee) (ReplayFast.packedGroup 6 0x4774248808d0a9e07d407980ba9b3301546cc56ab82ba35c2b54c08923555a9e4288860a96b18d4a5a800f10655a9631a94b4ad4700f4a1756a1810e02343f2569f882258f2a12c58f0b1a5092b4ec8710ad9327627d8c9cad37020c21b569988fe02fab4bc10d00515a563cd859aad27010c2f1847110655a460dc961e942300fc0dd8a108a97152c26384c30da64e02b47c07124855a3623891daa7e701249f9568b881e11bcabf56898a5e01ba92ec65f24ba4c9ab43c4a5184539de73b8c8ead0b15d445156838d6a1ae4728567b87461b443c14db1812e36c230cc0612cf51676104859c8c27186430985d0ad031b3c38c567f8f36197c2d081dd093959f600980210179454e8a9823aaa230284a88567b8bfe101a9c3c6d70a250d561aa9386acf33d641618fe4acef4c6c15756758d3a1a643c156738da61e0c34e8514a03f135480f567189d659be26c9046acdb17d411c566b8d261a443c1559783f61e24acb83b0acd31cb41b3566783f60db41d752af86c6046439b87310981384606592ae9c1f384470781f48fa31f4440e83a8accb1b3436585d0acc718dc69952c58f2a4a4c36586b50e3119de32a84a50ced42ee0fd92c4a13b42d485d84d9213959860fd80c90f1619542528678acbf0cfc3135655867246c2b28c3f1240e07ac24e56438c3a4832b08c603062e1c443299610a58b4b1407556318a4a0fc42144e138522037433596312319343632681ff01a6594414494bd1a1a0f2432f87e50b2e1a14321915f2cba0574b2a877b07460e840ad8125025a4834156965f038e1d3c70996431835597e0de874d22ae384c60d565d83fe5314b2dc753038559660108454acab46ac9e185c922bd594607a8d0dacaa034c32f87e5297a165c0ff80fb1a1a59442cb865f2cb2026c6b7cd6f000959463bd85fb0c6a457c8ee81f52ca245a2b2cc78f11561e0c39591dcacaf1ad469556558c86197c32680d30fca59548b491dd25a95956a5e83c907e61924b2b80c30c8617443c7865f0b2e1a64b2a8782acaf197ca5e864d01a61f9432183f1004211548b485cd004a491ab2ad2d52ca7505c04d8004aca3142402f840880df1b3c289406d80de00040364385870a4e82b27c0410bbe45dab26cb9f06562ed2b25c63508ad592620195792c8f17ec3c15645a93e187ab21cb1f1b39590691181c2ac7f120cb1ec5e322ed167e3cb85350b3d58ee0958125074a4a2c0fa817f25dd16069828580a667086414045818b02228c9998294ac73306452584a5182158c69198280a6274c4c18a562183f60eba8b3c13b02d12e8634a84c097332e848b38b8506d62e628b3c37706da30125d0cba122ce302aaa0c5c32a81586632a92f2ac0b24d449b8028a9cf01f4028805709394e4e4518294a597015c03e43df80860f7a0e9c38b06762b620e7c1472706469463d94e6839b0db4124878b0cae073413681cf03a64e4a0e6c7f50fe6204c40d834b039a4b2a071c0e31ba1578610485352baf1e5c8cd52f38f164bcc1d555bd86820cec3605537a9d20a52a96c5db0b7a18cc3888620a57b0f2495e54f9a2d622c2a78c205025a4f0c0e054e58e5a575aa5fc72b29f1523e33e952ca69b1cdc9a6538f806252fa970c7972a6d0a9636a82a49fbf1cac9704e918db653c263dc5ff29c915ee399857a98970e249c74c398cd6197c1464b239646312c61c8c7a98970c7c1958c4a98730c8c61c4c47ac320aa66238323065630da023c769291e4ee4a4782a92c6e56b4ade804723721ddc33f828d1fbe19a433594c323624e04b0296212bc23a446235621a76a5862b02d0012bf33a446584c47988e0c7c63a548fac6e56b4a4755f585c61d3c17455ad8cfa57e2a47c0470c6258dc15491b90efe1df43b487772b7a5884102815102ba01c4a8e80f10cfe0a3441792b703ea19a433591b1298656b4a47865107c6120aae1c607195d523e3bb8095291e154caf755ad8b6e1afc17682e9070e56b2a8ec7530e9a0bb29dad04d047e3f1a95ec5f70ba1473e8888f4908c644aa7e4c23f1f91443623684671e050aa633f82a89d2357d46504abd871a0a32508c4772579223e5048a1109622802154d23d111e473c55e93050eee58c4b1b95f9276a011cabb923d270244341548b972a390aa68e79305008e58dc4e7960502b648f432786312b860bac10e82a91d21570e3b886b705a60aac1b0821b245d44368e7864f2c6e011cb0283e30eee55dcb18938102b648f455e93052bf21ddc9da8b43195e404c5cb95c305d6131465886071942451c8868facab871dc416995c306c15476329951d2bc158161b49637247a473c55e93052c0a2d0a55ec585016a2af2abbc0572905473e91e952b008e473c44781ff0b7616e43bf877d2ae203449e19551829e07d28e7c88f2a561afc2dc85b7008e1dfc3b8877d2ae20344aa8820500ee056c0a7833100e2473c0fa5551ac6e58c43b486530ea655dcaa8563780f6011ab1ac8b31eda139c2668fa8ac6748cc241563182ce011ab17cfd704c23baab16c03d22f958ae2f183e291230154448562988c23cba61ac56919c52f8604a8553031d2aaeb128a9b06ea30d41108be095372aac1108a9aac4f3bac22d8ee8ac4b3b6c1308fb4abe75894af98f66ac4b13642788f5eac4700dc7ae529f8bb200dc278929f0d6534de5b58d3716a1))) (q (ReplayFast.packedGroup 6 0x146c71484eb1cdd146e2ea851b09c238b2290c4590baa16343d686e50a36352c70f969b0a422112420c4590baa120423c88410a36369a420c5d50c06163c2c58e291c9639bc2758ccd07a24b3c4149185086e10f403f85b11be520f629184a908b237542ea8475107a38a41e8882d10e2477241ec4a908ea148c22c8dd50baa162c28d94431b8638b23d6ce291ab62ca4725452389521164083884f08fe11ec23885231ab6392cb4d8841106a213464c8d2d285a219a291c1071baa21943d6884b0f464614291969b1abe13bc41e4523a7da16347278d2509de4fdc6bc8e330086148a3d6c10710ca4fb46ea8a6509de1eb44208835107a3264687804322ee1034a128d22907b4fb42c68d0b1a724fdc02185231a9d1eb69f6858f0b1632ec6a88d0b1a7210dc21e804300fe35148bb840d1a9e509499393b3107a099c3d68d4294cb357c64c8d3090cb041c6ea93ed10ca12cc4298855109a210c4378a6519773264b4d8d2490cb163465d8d5710ca353ca12883910e2299265dd3ed0b1a32ecb4d8e471a4a326442587a327ee21947194cbba7da21144208871109a326469893ed0b1616342b781951a1e010c8bb939f0a5a337a64cc58f2d3921962068c9c90c3163c2c5858d1a66382c967918d19a632642928cd6909f12a422c847f08f611c40838dd50b1e213c2708d5f1c9e5a6c4208835109a50942558e3d01ca50b4698484f820e37542c7944310c221943d19185109e21bca1284ab14ca5a6c0728e33285a3492532c58b0ada357a254c4a914ca505c69f4cb59ca2125c24e808d01b600a2538c7970b3529962548a65020e29b601e883294cb12a4a3b8603095233f46b28dc90136041c6ea88331866003c65a845f14e229940728d1694cb163453283f119be58745364a658b1e333c5328dd325c2392c3728cd094e3117c0078cb701ca29c46e98e4b09d235e2538d631013616341f88a7125aa29ca538c58b0b1a58742ba8a70996f34b42748d0e996b37542c5858d196a330c65d96a5198132d62c7858b07e232e465a8cb72d4b15d4b18cd8709d239ba6e4cdd50b1e16342358c331b7a32fc65d9631196936f627084ef1b0536b631a85d09acb33f4301810708520f7267ecdd519fa505ca3b8d3f1aca13742778c33081a041c419800f27da505c2c78db31a2e36b407294250956213c41b4cfd820e3754b5a8833001e010467e8c33081a5ae42598db39a7e36f46e4845f2d4a36cab5cc853106a50946d656b5820e20cc0208cfd08d634fab4ec0e5095512a62548da6965300d4b4d883f07a912a66ea8107095211a4233845b1a7e36cc2ea8589079618d473991e50ca25b04009802b007e5ab4002915b2d3a2ca46e4569d8b1a399c6bf857509e2337a9b3c67f0f052eee2ba8cd48953180c0838dd50b1e16345dd969d095612a4070866f0ca254ac31585c50c6a5ae405f96b5013a48b45659367159d5ae62c592b51fbe3312b5ac5d50a36163c2c58d51086a21048c28835105250948d496b907a15a762ea851b0b1e162c425884d0f464614415942507aa22648d483d10056000c01a84d9086e5afc328969d2d825ad46ab56c1ac3e02348f28d0d01795ad6b5a8d4f1a1616fc6ad9421882a5082b4ecd252d3a392ab5fc5c50c6a391c7198e4b27e235e221ec58f0b160214317843cad7b163c2c5858d19d60fc466b56b18f224ee28adc6510cbe1e3c39587830da6456a083c5e3020d5a760ae8d78ad23213442056718f2a1b3c38b4867a84a38e2290c8670a41510e2c69442aad300f420892caa99b19bc14a52ad892255a25ddc58f0b1a2eec5d38bbd2d622eda083c1071b4d373e01f96909b872194437856c9b2b5094b4e883899fb53346458525197d332e072815d1a41218e046803f017910b623c808d0179041e6ea8dcf020e10b22e9c43f199510b621684671b9110b62e9858f0b1633f441487a3230a5094431842d086e01fc042858f0ba633f441487a3284a146c2da858b0b1a370c6d692ad1b2a13ec12e825b259e46346694cfd87a213ac6e448639b5a174c28d8cfd1b66370c43192adace236f425992ad07a1218e2e985b70b1e218c27d88991056213425580e11a7e11e4a319246a99b163465d4cfd8ba6146c2c7858d013600d4b5683d5105a20ac438884d095603948ee8cfd10c613ec727848309d632ea67ec58b19fa399a8eec58b1cde33f6275856c90c713ec2db85b30b1a130492380190816102421f8415197613ac69841079b9e37542db85d3020e11a401a851b2d5a0f5441487a3230a5094b4d8dbd1b5a36cc6e1854709f61302083cdcf1baa174c69f886309b25ab4259802b006200dc4298857106a20b4a1283d108b2116c2dd85b90b6a162467e8d171aca36b46d9805703760234a668029020e4772431cdd51b9e34fc2db85b50ba6163c2c584811b7a2ca46d9845b0a36370c4318dad284a5aee41b87a3108620a421b800307a9218e2c693f109f635942788cba8a37163427286e507a2218c28d56b989b25ad2b5bc52524095a6e2c7858b2d355ad66ab8d391a9e4fc46ad56b38b1e162c2a38e5308b62264414882b230a213421b84ab010603846b084810afa02fa666c58f0b16163464f8ccd19ba338cb58c3f10a4a1082b57c267051d5ab626c96ac9b9f176c6e756ad87ae4ab4259c58b0b1a1a2c25951dd8072) (q (ReplayFast.packedGroup 6 0x21440008003089639ec1f281071baa11ac65f883309de010c6c5444b87ca041ca098107079612a41f285730002375425588450d06163c1f28cb90b16331422589dd095200041e581071baa162427d84bd0aa612ec65f8e51108213ac24e8d871a12357c0ee80d3241e496469848458b1e32e42c58cc513ba1a0c27d84bd097632fc65a884109d600fc6c34683997e13642758e6689570f2c1f284a90ae6163c65c858b198a1124682858f1972162c66289dd020e12aa2b9c4a907ca041c6ea85890d06119c235884b2342341431a8e730ae602346e98e730c6a34141e585891c4a1354422484ba822352a341c3e5020e504c00084a907ca0f2c0838dd51c5a11a46af86351ce64794425800109520f9408386831ccd212e684858909b221164fe915a8d0718d47398d090b1215ce27e85510d061942254c3e500020f2c00181071baa162c2c684a91096330c6758a050892112c66f884d0ae6213c9cd88550832215c4228d871c5a399c234810d1abe00fc01493450ca1215e2c68cdf08ce11ac2b584d51ae2352c5718e25272206e43f784c51bda385c63683471bf1215600181071cf6119c2358e2f10a345246b0484f8826103473d84671c5d21362d4884b80024ce241cd5e1195515ce2778841083239ea254c58f0b1a33542998c9687cb0f9421f84a90b1a163c9df8cd489530f9408385890ae620e429285270951211626c84dd1c5a4a3c6c348398b1e0f9421f883919b614ac64d457390720f9421f80010006041c6ea858f0ae621142958cda8ae7163c29285270ae6334241cc3e5087e000400181071baa20e4294852d108b163c2b98cce907314b441c484189e213bc71648398dbe193431344a9a66e1e4439581df0c9a59121f2c3e50a5212a41f245d381a612722b9ce7b09d613bc7178d8b0a47010c8bb43e58b1616349df8cea8003162c2c683e50002148c2bf8cea8a47163c2c68573087e3352000c3e50006041c6ea85d31072148c000858d0a66337a000c5470002187441e8841297a4e6c2c6853319de1a9c616923d051521062c7858d1775148e2e98dd5020e000c41c854723b6000641e858f0b1a39047358523083638bc2ec84d92d5a12cc00088408a4739ac41e8e410b1e16342128d350a46012c2598841a8760faa41ec40d082a104c69a8e2f1cd600c42ec96ac9073174c1f2858b0b1a14cc67547ad871a0a2a2e9c3e50b1616342d48575194d16a62c68ca88adf162c2c68ca68adb14a42c58cac8953162c254451bad7a32b225cc777091e14521f2c3e50b1614a4254c52d19590f9629484a91baa041c001863507ca11d42a68547097213c426c8d7f1cd6341c1e585891422355c23489dd0a421d1c3c1848f265d12e625481070c6a0f9423a83cf0796162465f89fd08d2456c1d08cf7280a16a467f8d0118d61d4c1a38d02895716248ad44a99baa18d41f284750a8e163c8f284a908d2355c26c8575199d0f9623a85290a8e146c25583e5095112ae28d8dd5020e000c2a384ab0a463414717854d0c6a0f2c2c4844b097227342b683cb0a4245b428a85f3091e465c30f456d9a0a041c2c4801322b5148e95594131cd613746c544b987e214ac00181071baa163c2c5858d1c5e389470e841f0d16348402583eb1072215c25c81051bf20874290851503d654bc24e43e58c6a0f2c00181070b1e114c8f289ef19b2003c8aa84a707ca29ac717841f08261484ad985148a3714b4255854f0a9a151c31a8003020e37541ee8e2f1c4a13746b8851b1a0a0f2c2978159101e1244af789cd0a41146e68283cb0b1e16244f785210d0512ae255851a8a4317c436985d08a3714b465044ab8a9a000c08385890a4a166429383dd1c5e3414a4f86248953163c2ba8cb880b709c463d40038952148c001851b1b4e11e424084591baa17542c5805b07a220b443884ab0ada393a255c58f1baa175402d83d1105a21c441491850b1610d421e862b10c215b46fa405b8baa13ac27884d91c9e361c733805b284a38f49f885bf0b8a50844308d311bea226441f843c80b7163c2c596ba8007146c29184a908b237542ea858f0b16016c24185211b4e15bc2559425106e1e8c421882907aa000c01a84371aa115be6ea85d508b213642b784fb1baa175422c84d90ade13c43d68b290ba634e23d6cdd509e235e42e9c10d0af2130a2b7cd571652391a290c5231b4e12a4291805b0906146c22c8dd50baa180c2c683d110521e8c4289425096612ac2908d5709f633342ba8cde8a430f44415884d105246142c68b291976391c20a8c9c8957353c5948e3280b7146c29184a908b237542ea858b08ea016c29083d1105220b43d18871284a12ac2b68e3c895737542ea845907a220a442884b31056213423a856f14ca12ac733456f88b237542ea83d1105a21c42c5856c8a43375425485230a36016c23a84590c06163c2c68d4b1c5a15bc70e85211a42326442588510966389427d85d3199915be2c58d948a4311d471684590b1612ac71284b310aa21bc2b781952d5512ae20a858b0b1a13eca2e843f19b9016e22c84750a4238b426a8e2509de35c40868d4b0b1e163466584ab10961e8ca128e1d09f64fc426185bf087e50845338cd5041a03ec02d840a8a43175427584f11abe361c01a83d5105621340ae8a648a37148c25484591baa21042908475107a) (ReplayFast.packedGroup 6 0x330a30ace7509d2362a223c4af078e1634021810d106615e443083f107ea2814014844b088d11162c688d914e60fc425d8ca8887b37540838001028a0fac25785a900061634222885708fa4aac21e862b099e39ac30a8d288c570fac2d480010006163473a8d2d0c2b103cb4580e5192e29ca257c43f1066010c6de96310a8e111622284e909ba398a222cd83099e35fa21ecd57099e356a21ac3c707d616a40a28001020e16342df85c307e6199c6548497093a10fc0698cc3106629cc01e84a70852185467643eb8b52333425785a919a6103c2c78107000600040a2858d19aa27bc4f88cab088a333c6ea844b19a212ec2e884351c7234b4725804b07d620dc421843d0c6e37ca21ac58f020e05146ea8001095e32ac66784e1086a32dc66e8d30886b163c0838003000205142d4858d19aa27bc4f884af088a333c6ea84e909c2112c66884bb0ba218ac669840f0b1633dc7278e3d2c62012c1f58043106e20cc4218459086933de2c781070b1a05142d484af088a334c207847d19ba34e46ba8d7908be5a6c025918107d533762bc92aa99a7163c0018001095e333c6ea8e7509c213a473d94291b1533462b081e30a1e103c660ce75099e39aa222c58f088a333a65dc187005111162578cab0b1e27c44f7858d19aa16a40a280010006041c6ea84451cea10a426783f907ee32ec7354445820e12bc2c789f113de163466a85a9028a00046ea8cc1097633342e88cbb088a50f2666c58d0b1e49b466a4cc18b5212bc207858f0b1a33540008b2e997712f425d85470ba2113401480431b7a58c2257c58f028a00046ea8ccf095e32d665a84e509c2133c71685471c4932d671484d909d6398c2a38e6e8a130cfc0b744af800212bc2c78107028a32ac2d4842b084617cc2c68cd513e227bc65a84bb0ba2141c28485890c8e32e40b581df040a3302257c58f13e216a40008cab084610ac2f989ef020e163466a8145196a12ec2e885070a1212f42c484af001e062c7ef864715b604c465c923d18fa32ec6658331164e0b6c90e92db2b6e340a665c58f0b1205c492181df198329ac45584a719b132ee3c695e2895f16342c78cd5028a32d425e89ef13e216a40008cab08460fe4014803f085617cc08384bb0ba212bc6678fdf0c8e2b6c65c856b1b6532d62c78dd5020e00040a28cab0b5210ac21185f30b1a33541fc8ccf13de27c4225884d0ac2078c0c581870a2200a43678cdb0d4e04bc6114cab9baa041c0018001028a16a4655858f13e227bc2c68cd50b12333c42887c70e5632d4287850d109a078c0ed81ed028214842b0844d24b121464288e74996b163c2c68cd5027a37540838003000205142d48cab084216342c78cd500de41b42c781450b1a335425d89f113de4a4c9204cab8b1e107401e8e75199e20cc27085791cf516a62c785a91935326625d86d32a4d16a60a28001020e32641e685a9097627347288ca90a0e0ff42e884490fca07940f880d314b632ac65784a725ae323a655c589115532a67288497093a11240f593870ba132662c68ca9028a000464b8c990eee32763b8848f27aa144264cc13d0002325c1fe83c9028a041c288876f0da6146c3f28449139a174228dc1e5092215820a2c0010b1e162c2c6814514ce33ac66b851b192f143c28681eb0eee12725ddc2090b450eb699883ac965359642e84a6780022842532c09f033d0516000814514231e4493848658f22466a0a2c58b028a32b2428c4e51c5d05162c58ce30b16163c66b96bd27362fc4000858d19d64e0c62a81071baa0514662885119e2129c53a957f01a612743bb86390a261154abd800f10662d9c1108de509ca3772428d6bd0b1e162c66b872f8cbe48a424b80910adf18d422a41458b16163c66b96bd27362fc42c68ceb2706315450683cd295611040f5916d028a12741ed955f084600ec5b382211ed111069c392070eee1b4c24b84410ba100062c7858b0b1a00042b7872f19d6335c8c6885109f6125cabf865f051d2146000856f0b1e162c3978cd70b1a33ac28d883c909b213471284f11afd213626c8864907b125c24c877703d61452397c00100063754428872f109a20f444cc49709321dc40f28560909b2144000884d092e0004428884d10c255fc1e6856f020e197c2bc886f0976394450a88d9094e2772437c58d10de33b2426c72f109a000c6ea8413081a10547178d350bb213acb598e7a90df1634abf8861109729cc2bc84a719851cbe42880010ade1cbc43783cd020e16a44e6884a90df163424b84fb19511cbe42880010e5e1f940f288678e561582397c851000215bc42b8003020e197c2bc83dd191e550c397486589ba35c2430c49709321dc49b648578ab2156c3b8937490ab063497e48518b1e15bc2c68cd50a5a163c64d484d8ade163466f856f0002041c4268ca0909f162c671484d8b1e162c66789fd19c627fc1f884ab2a26212e25d8e50908b163466f456f8a6615ba2b9c7910ae5210670f84671c9d1cce22d845d1c591cbe729845b1c5d15be294872f0aea15ba397c5290b16163465380010e5e4ddc701472f8a521a0e2c7858d192d15ce2ba958b297d12ae24b87e509f60ff40f2844b0ac112a6a89849688971cbc39985d087cb197c3f24001895214a41f28001000637542258e7b095638bc23384eb197d12ae2258003020e))))) (q (q (q (ReplayFast.packedGroup 6 0x400186950b5221144258103089204f425c44498d221a5c2c4966b239a511467f8d0118d60d1c3a88d02800721144258103109e12a400189fd086a394425584490ba21b5c25783ea8007211442581030002000c2f285dd26823282001c845109e12a442581030b1227f400144a9879a0f2c1e484a8800739440018ca90896174422487e503e212ec3c1484f9096040c42745a99096040c2c58ce3108a212c08185a910c221461f88ca08b53211442581030002162442881f1092659ac25786d713fa16a2428c72b0b120004422885107d6212c08189fd0879214634a855d03c6079c25c966a908b212c081884490974b4c41cc74d000110fe2ba92d2820710fc969843f0206162c2c685752502329a24ac32f242911163498695293110fe08184450dbe000441c874d0b161634675872b140a281c2c484950bc210fc2248cc310962b8c2b58e1b10ae4f24636837306de214461648579c36162c2c68ceb0e561a5426285530d820d8c636836f10a348f4641484b8e5617840c191690d2a4ca42e88e51038a07740ef9647093920e63a78000892b53ec34a8856888b040c000858b0b1216342228ceb140e2814734849515c620e4616811d10961cacb4186b50d721d4443794fb2652112467d885090df1cacb4186b50d721d448ce94fb03ce1124428c1cb0f0507560ea875d062e0584a9e80e51a1d212e222858d020612545718839185a0474734858b19d600042c4884b1a0635b4994886f20c62144085820502aa453c5398d1f01ca3522437c58b0b1a33ac62991651bee0a646368853831a1cdc1b148518da2418c09d86970f76063442a91cd092607d2426c3411069212e1bc8c830d6a1ae4ade8834907311140818e690d76000241ac2070779125622281030b1a162c675800103fa1252315c825075d12560c191690afa4ca43a781c4888b4a04081858d107105162f9941e820700040a281dd03d6111408184950adb1d342d044958b1633cc65684418d9e14ac9034103888a05140f581dd00021a943b0858b03a21d7436f8495141e283465683f10ada18ac28b92070882325c348861527ce1b04301816d247a0c5c0818c848c57162c0a28445092a32b41f880dd17e207c40ee81e50b1214b4936938322a631546f2822116cd18562108a6d085115b62f285dd0a5a108224ac14503ba56a2222c14503ba56a40a281f10b120004222966b095e12ec24b83cb0ada13f424a89cd086a32a224ac145088a1254257856d09fa12ec24b86d70d9e1b6c0f88589000259ac00086a50ec207443ae85a9002616ec50c898b10661b0491e8421136e180c19081038762040c37645a9887a00022b6c445028a12bc3b7800103ca12fe3a6855c89771dbc283851a895f07c40f585890f0612bc1e483fd07e200044e685e1089512be28a8551092d12560a281e525ad11160a284950002124c3a68860828b0fac0a280010a5a04f425784450932127425c8695087911160008445028a13ec28084bb091e1d3442b44bb8e5600042c487830e9a079c2ae44af895e2732259ca39094e2daa257c529028911160a2852d0ada05121f5c66707fa12720a2c001028a0fac3bb8445088f1a5491244458eee549400084470bc239421f5c145000216243f2849d07d60ff422244478b1649c4506444587960004222859b0bc218d423a8b28888b00042c58a0d087b0f2c2f08dac828b00042c481450fca12741e5844907e20ff421a83eb0ba227343a6859a87d759ac34a869103da14420a2c0010bc200041f586950eee54943318667028a174221ac5e100010fae3bb8c9d192d05160a281878aea166a0a2c77726de2732000ca670001041e3b487672ca1000e2df85c307fa32a2000c1450002000c0838dd50ebe07542c685a907d610d421e8851196a46340c383cd088e0fc41f98a0517de112c25787e50ed2197c7288ced097e12cc67786a7185a58dc22284a7198615e4968875518da0da49b98bcc89670fc42c687690eee32d48c68bef0e362d8463d84b31ed208846298337187112ce2c6865f19da1dfc2c481d1096630b419e9611190512ce15b8fdf229e4b541a08292895f16341f585a9088e0fc450283f3030e0f3421e81071baa16240f88495095e493c34c84b3185a1a9c9058e68896712bc1f580d70b1a16a422383f1140a061c1e683f5021a04bc01444af800216a40f581dd087a111c6ea8003086a4d94428444787d637540008145086a10f465a85a9092e12643bb865f03d6481c43741879baa00040a28435087a32d41f588991baa00040a28435087a32d41f58857109a000c42885a9020e16341e483f107ea0fcc20b8a050896146c2b087e50316061c32f802919da00fc42c884a887b0fac2d4858d088e10f41f580010b1a12ca21ec3eb028a0004083858d079a12bc1f585a90b1a111a21ac3eb0b52051400081070b1a10d421e8447078e1634257ccdf097627f4654443d8b1a00041f585a9000610d46ea843d095e103c259cc9719bd12be2c68429088f0fc466f443d8b1e1634208841d2736390473584b310a620d41f491c70bce4ba46f444358b5200040018dd5086a10f420e8cc0886b37540838001028a0fac2578435078e16a400184470c2a103c24b957f09321ddc22281eb01ae036c90383eb0cbe0f1c2d48145020e16345028e5119da12fc01484a707b6) (q (ReplayFast.packedGroup 6 0x43142368f149a4b1e3438f4d239952045c8d24d21a042411426d8f609a3f1ddc3b4871e9a2f1ad435c85d09a1f4134373904e9a1707f4b1d816c9a134d8c6848f8509ca3e32684c4e709d24332683c3a501aa02540fa4d05a136133c8514d039f2e13847ca4d018e663d0c26c8f4a99ff18fc1b14cfd837a04c267dc5fb0d9e102a67bc469006a0f52677c6cf0a2133ae23c944a99bb3d9466dc2bf1fe533662518c7c99a7128c5ab4cd181a603342294ccd806a175c2f58d1299974014372900699831e442bf859a9977413c80982e11ec132de32f9582996b034c1f24bf586462fd224dc66b01ba15841d2859709364e6c03085ff196a4b74294880f027a466c04a91d90ece4f0408a8510996b0e9403d853323b232ae09d94ea853b1a3415e829c99531b6ca854ca79ad652ea64ec3f10ba5325e103916694835444520454d8c7a153422a4641812e190412d4c85acea131a641c6d12ca921363cc884c98cf568c8d74c5581c20a4a629c0371b5531362ca932097e34c6c15a4befa2ae306a5f4c0a3033d2aa63458101253129b613b91e694cf142c2054a19869e0ad2502c03b2d2d22661388dbb104d21be0ef81ed02d521a60f1836290c70dbc966817727292186298920481ff359c07f8dd690b708d411985bd2981215e0c18fdf0afa07140e3847910c5214606e967529dd213e12b808f2ac515262a484c090973a3c75f4845aa322cea420cc59115920f620d935e848b181c122483990724a84817483988be11a480d480d901a3bfc781845b1e012036406909908be425a406c469214d1d86b2584828ebf0454aad932a8ebb175c7b74733899a13947a346838b7a16d431045a9a1a2436c24390d68b1f17042dc86208b13170c2dd86208af70a04146456184364cca2a1d32b038114261788b08897f001c1d083a3155112f61d083a305a20ab225dc709257d0a762f582f1047e183443e87ff0ffa089c004829c895f16542cb840f000511362528bc2888b1a14311443d8e9a1d3c78d4435886a3dcc26c8f70886b13c426d908287f30ecc7f14395841205b217ac5670a850756434885a83a30e943348782800717cc201400180020744299852900061a0a0e8c8390b3a00020c3c791030d000600180010b1e162c2c68cd719aa27bc4f881d1095e0fe40ea87c7082604f41ca85110d221b3c99f82f5031604bc91143958b1a163c0018cd5000210d425781d107ee075420987c7027a27c44f785890d2a141c2e88395267e191c65c8ccb05be05ac0ef921c872b16342c7800319aa000421a84af03a20fdc0ea87c70b16335c4f889ef0896162438591e903be18c48d141d5895e16342c7800319aa0e5429586cf0002111c2c78003095e163466a83950a561b3c2c58cd7088a000491284bd03aa113421580430879113601d843d8d7604c20eac58d0b1e000c66a858b19ae12bc1ca852b0d9e489425e89ef03a20fdc21a89f10ba2333c22583f9087a075403c8029089a20e42af41d58b1a163c0018cd5027a12bc295844515b614240b5816f1846081c102811d18fa0754535443d831601e4911439583a216342c7800319aa12bc1fc843513e227bc2c58cd700020bd40ec81e3031610f41ca86c100f204bc9e9443d8d2a1a44296851085eb163c00184350b16335c4f889ef0b1a33540e884af07ee112c21e855d0af20bd225cc52d24490bd621a80030b1e162c66b89f113de163466a81d1095e0fdc225843d0ac20bd40078dd2887b163c00184350b16335c4f889ef0b1a33540e884af07ee000434a883908790bd621a80030b1e162c66b89f113de163466a81d1095e0fdc22583f9000212e434a84bd0ba200a422682f4897312bc0e8858d0b1e000c66a84350b16335c4f889ef07ee112c25f80008317062c65d44af8b1e000c64d44ab8c9a4f6a0e8c58f0006326c001858f0b1a335400081d10d2255820e8c0030b1e111421a89f113de163466a800103a20e5409e806f0d8212ac93688330c8e1742255c58d0b1e335409e8adb07b6010c01e8041197205ac0b78207040a31f4535961305ba027cb038d48872b16342c784aa83a3000c2c7858d19aa14b4001858f086a163466a80010d4a1d840e8875d08424e0c3018c4d027a01bc5ab8cdb0d820c8c376923d11420e5463e44ab8a5a3352222c0030b1e162c66b857d088912a609e844983fa05aa222c0010006163c2c58cd70b1a335421a8449095612bc0c1844522ee010c254444593de11144f8857b24da1742257c4731fbd12ae2248435280e000422492a90971112600080030b1e162c66b8445030610d44f889ef0b1a33542c48449095632e421e86d70e9e071c0ef81ff14d6129c66c865b0f1e364a255c4490002000c2c7858b19ae10d44f889ef0b1a33542c484ab095e319a25cc74f039112be39b83a1088a15ec2e886d70e9e1d0c3c1922f101912ae2c6858f000633544f780010b16335c222843513e215ec2e886d703061d7c2c4874f038e077c1008c7d0e861cac326878319b22f0c91781cd17d112a60fe81c28893163c00180010b16335c2228183089210d42c7800313e227bc2c58cd7000232e4399843d0b7a4794420443d889610f42af44498006163c2c58cd708f23f7a001c0030e860002081c4970a361f92001c0010206212c42280030d2a1124428883c8893212c081858b19c6) (ReplayFast.packedGroup 6 0x19d61cb839d0b1e259a339ce3d142d03ae71e8e8f12ce219414b80eb0792145c1e38e33139d03ae32b86030a2e0f1c1e483cb11b6031c4e7842300ca03ac25289f10932125c0f587770cea221c33995bf1b16230c3a9884c8ceb031c32b87f304de087c18a898d23be248a075c675111a1f0c07581f71cd13a3e71e86030a2e369c2c789f11d1e236cb3080652b5e273a747c0d10b72170410280fb00f6188a32bc6550cae39ee4f88da712cd38f628b8e3d1c8239d64e385192bc22752737c685084139ae14388da9ccf281c28b89c91c7b4b8c1e385c107925784920842091ff0f1c1e48e3290cb38b44328e3d11fe145ca188a069c7b219471e8e671cd324142c289de9ccf219471e8e3907961d4c4328e3d120a3f7c28b89ff139e286c50784b1109a230c7338a171cd210bc4f88de911b6129c0fd83cb1fbe283c21789f11b4e259c06386570f16172c2dc85c70b8248ec050894c9cd30f1c1e583cd21ee3cc4272874d1cc5399e1e383c9100938f628b879128624a0447b47978f2e4a02432c8651c8214644e38e3d10ca1b7c28b8dab878e0f249718daa9c7b21947208e398a3227fa717ce2f1c72118c71e4e419c5a281c3c8928113912196720820910c9398e1e383cb079a44a4231910e9ca70f1c1e484cd099e13d48794e4f878e0f343998f23099e3caa432c51710c9392e19a82b09c8306447168753004e00541e68a071c8e38f44ff8e41099a139483e8f8921ce0b640984e478b9616e42e385c11436213471488c29c830f1c1e684d109ce431a71ec3c707920f3486384f5218138e61e483cd1e2213d478b4e3380f6108a717c3c907960f3486784f521a938b628b8e249c530dec4a64e2587920f345974e1f813a067a70ec8691c373bb41308fd89bbb07a43c147e99a023c921a3cddd09050a7e368830e849b04141a3829f0fd2093267ec4810181265614390648b9f473c2e790f908ca3c92434c5cb0b72171c2e083c9079640cc815903d090e24fc24b84990ed207748cd894c900b187421045cf88c211b4799444585460c3c186876f10d10b36ad785b90b820b342e78ea7088a413448c84db84823f1a166cea7059a0cc4ad79001123216e42e083c90796090c819902b209a188c81e89a92b990b361e390212b5e25d42e58027078e0f2c1e69033208a0b344c182b11fde0a644e589950a7a412c26d9013100a34844e34805804e005467e44db9c3651fa166d5af1d4e25d416684db064a246226dd1d511850b361e69045059a13644e342cda0020b3448c84db0b7217042c788c320ca0cdc7e386250482413226dc3a72ade50c44e742cda0020f34822897520260ecc46184db059a201470e881f118e51cc4e793d713a538761e483cd115a272419c959713a9136e26d89c69c37009c00a8c4b0261385e3b787650e35380e14a828f074e163a6fcc53d283917b62f695a09bef3ebc26d913e9beb008c2e3825b0fdd37ce6f68023078e161405a87609bdb15e44d84de987920f2cabf4dd587960f344334dc38a2e58d24dcc13d1b8526a61e483cb12ed163e2c78283118726e43c89281135120d62ba89b08b1f230c2c78835050a37a42dc85c71ba937a61428d790afe241233cc7870192129432a86070cf1379618282389bbb1d4c9244dd58b0a19426e1c3c9079a14a428749cb87960f344ca8855139536f619d9214906b230c2c78dbd1b860a1441a85cb0b72171c2e0894d142e369c1a08d8b13e20324252865526f520d63c98753106937264c688ad140d370e142857f1af136f62dc85c711b60a142bf8650912b07641de458f9186163c44a4d8b94361e1c50b458f8b1e26ee100838f2491163e14283b307760d0400e85c10b1e26ec10080230b8e00546de81c9038a02f40f2818104ba0a046c5954e9b7b369c1e383c91146057c0ad842727b656ec48c49bb866a08e244ac8c30046005405c889491df23bc45688fe912b0f2c1e38483112926d68298ff1057a400a4d8c3cb079a513a4d6c4a313e122562dc85c7050a1942424d2df1092225247ac023002a02f2461c9b91186369c4d889b5135a128c47a49b58c9a26ea47ac9ad1186008c00a83cb256a15cc47a80bb136a027cad24dbb87920f346d9c13d0a5a143a293c6cf0a4e54924ddc9bb13520f1c1e495af084a14dc2c749bb9376230c6d389b1094a03240328db3136a26e495a8209266e23d44d681f7085e03ac95892de9b670f2c1e6872b0ab215d44dc4dad878e0f246d5c58f0841369e33583c90796037424f4d9583ba0a026c9d13d222213648a24d8b8b9616e442681d30d81361e0c1937e9b0723f46bfd2b513fd35e62dc85c70ca125de32f84968b3f167c4fc89769aeb03748c549f983fa04b40e24989931222b44fc459f856e172c2dc859f0d8235d439687550f2227fa6bac2b70b72172c2cf86c1004e0acc0fe81c522ae057ca1889fe8b3f07f42cf89fe825305f409481c49ae31a742604d6d8c3a14acb384d6b86724d3a1a6c34d05d935960fe93a29ac307f4a8d4d5f8bc219426adcd5b1ece0b047a94d5b857e0b2c7fa45518f0615446424d578e8e1cf43c145a38a52168a6a8c5fb0db6507a6a7c22120c1352e19a92749a9346ac0e14d458a5248126a1c07729f134fe2fd86cf283d34e632f95769a6b59e48134d31841a575a696c6310c661e0a694d0d921ba))) (q (ReplayFast.packedGroup 6 0xd2a21ec34b0ac64d6221ac0df07960f3421a8855134110d61a589a9141e10bc4f843af878e0f343d743998ede1d5212fc25f069711646bc425f9286237c12f8789079a0f2c06f899b10aa27ec18388fd03020e242cf858313fd0c1e0bc856906f62fa212fc0df13360f341e5885513f61164461828911a223d412f88fd013e26a44f3842f09463cba12fc58f1be9067e21a907e81bf237c06f88351bda37540ba89b10ac6097c1838d790b9616e42e385c10512230c3c4836f033e277c051894c860f097c06f8dd5079a45a46f688f70046005403d80c110b1097e06f83cd22d220d412f89048017002c035425f81be37b441a825f13bd0bd64d688da84bf0bd406f83cd22d220d41a288df0b96009c2dc80230b8e0f1c2e08015060e1e242c788c304be259c91e894d04921b0409882b312fa3d4469a4307860e230c1b780df1362158c6ea8175106a236c2e585b90b8e170470f894c860f0bd401180df1bda00541e69169017620d446f85cb004e16e491e86c10262236c91e8ed912f90bd606f883513fd037e32b879125a6195c95a8673087a05ec39288df0ac61d8c06f89e311f226a44eb82f512be24ec1ba8249102a0d2a17ad2b50ce623e42c782870f120dbc4658e1f1275037e3b185630cae10f4392858b0732237c1e483cb079a037c6d3858f0f120bd44f989b9085e1514504888f10321b1488c911d091221e217ac8df01be163c3c48da70ff2158c32b92b5087a0a1c3a9874d05ea23ec45b88e50946032498542f591be163c3c481f906de0bd441183ae81bf1d8c2b18023068a009c32b92b5031e10f4183896b11d226a44b0854510da1f5406f88c30a3a24aa06fc0df24090c1e3b1856300460d140138657256a063c21e839911be0c1c4838723135223ec32c931f10f6128c3c488b71186037c9eb43078ff21d8c2b18023068a009c32b92b5031e10f43c888df060e230c0fc836f10be26e431592e3139118ae3c488af0c5621b242fc8c306de1e240bd839907920f2c42f93b92afe27cc32c887b0d8a274c2928a0890bf230c53288dc860f19cc2dc85c7240a194406fc753242a083c1cf85910b96007401185c113520a2433f80df1aae07d418385050db91fe63b185630cae19cc95a843d0e4a162c1cc88df1402276447e87f91352279c2a2886d10321f5442f89630cb24c7c43c84a30f1229c4468485f8b1e14744a147f991be0f241e689088ec719bc3b147af9e42282c79d42f586de1c941e383cd0fa620640ce82f502361374937443d887a1d8e32b8d790ce70f1c1e5857f1b5910f64fd865711be25244d489ed07920f2c95a890102ee0dd432689db2a5215ac051843d1e5a1a9c4bc8673071a1d4c46193d90f12387c46b4673878e0f3478784d91e2d195e50787630cae277c33988df0f1227fc2b285cb0b72171c2e089a913e215144ea886d0cb220944b3894d2cce39aa339c9df13fe15942c788c312ce26a44f8931f138e19ca3b1c64d0caf285c3d78a0f1b160e6446f83c9079a162c39288ff13fe195c43b88790ec6221c40c87f91312217c4c688ad140e12c44f2485f8b16362c32b88df11fe21e442f89ff01d613e45038dbb139d279617a890513e237cc33b88da89f312c427c49898b9616e42e385c11b4e37a44b388db242209244a649098d8a1b1c4c447af9212277c50b8d8b0732237c507858b0e4a23fc32b88db0ec6129c3d7490993be37a44f88d8b1212283c4eac39911be23fcacd89fe9213195450b48df9436237c97189d491bf280c01183c7002a0f3450e8d871b92279495a890913ee237c05d84a7013e3cec790874d141713647a049f7906a284c3c88dc913ca287450183c907960f34abf93b913ee1284217911d096227542928a0a9b9315fc6c3c3c70796361c6d6c4830046005495a93050171361e50e8a03004600544f28791106a4ad495b8a13121202ec46f8565013e129c79e4d8387960f348934d6b8b96009c2e383830556392c9244d059c3a404a634c3b32c0529c614488c2938f26a44d648ff87920f3436286c71b9123be06480c71cf51c8e1e483cd0d8a1b1c47740eb8a2e389407546738512236a075c51701d619cc53889ff0e4624147338027078e00541e689b1141e12c42b3910b11fe139409886bb228123fe07583c7079a23fa391c0eb0a2e19cc9e28723140d23fe8a68f95100b134488547238a2e03ac9e28d870322360c50784b101d60f348238517078e0f3492d467381d6145c73386730b3a27fa339c9c701d614649358a1a8b1b132c7c840eb9b5a273c6d68e2d1a0a03ac28b8805142e19cc0118015124623fc46d80b90cae19d42c683cb079a06fc0d48d6b109a263446186c90f1607ec18f83b1103e206c404887726fa1c8c14b8c6906c6283c39289a0900b145c1e383c9100a36b471686731a0936b66d692e31c5a39d46824dadabc2145c6d68e2d1a0a271e4ea8519138d35ae0dd81b51ad5341650380eb0a2e008c00a89c911fe50c42bf80ba911b341427284cd21710936347824c90cb07f40e0851f83c605b225ac51f09ea041434796a7096903ae1e383cd10ca390471e80eb13fe14643a687531b86394c7278e2f1cc6391c1608905025a25f23e1c3c7079239ba075ce3d139e03ac71e8e410a2e0f1c1e484210c3a19ce71c8a1a81d738f428b83c7079219cc0758421139d) (q (ReplayFast.packedGroup 6 0x2612443c88725c62702443c4a325c6231243dc21910f355b47404877a50201f2436c5bb0ca121a62e485bb050e194240ac815137921262dd85c90ca1205640a92e313c120562dd85c923791f0e06e866b0ac107560ea88ae8f5f10bc42443f987f20a344b287af0ea64d623d7c021002621a43d780b90f86574a3d7c92910d2239c3d7881510d2239c3d789290f8625740518ee290d34ad44b247af92520fe44ac836d06ee255c3d7895290bf1cac3aa47d78b9a16ec3e747d58a0210221fcc21d04320fe46a5895487f321dc1fc83410faa217c4ab43f9840e0fe43eb890c906b0874096838b05c51f5e4b688690fae0c8c41a89690b12181c85f874f212520d63ea89570042004c3ce8289077a24a445e883512a60e2c47380b9013a3b8241ac29910690fe643487d512ae087419d895305320fe2434c7d512ae21b4434895290db0cec4368877a47a254a436c7d512ae0dcc4dd88e68faf087435287d706d221b48ab82e512a521b6436833b12a521b63eb87d512ae21a61b8892890bf0a644868835843a0c6c7f047d78fae239c4dd838f106a254c3ea8957043a3f8c14c833512a920d63eb88e70d4a08741c5833b05c920662c48607202d20560c88021002622f405c87f9813a3b8a3ebc7d712da1f544ab821d043248f44a987f924ea255418e82991fc11fe691e89530faa255c19a8955053208741fc47d78d4a08743eb89530ff20b0c16483411fc11fe635287d712a606443ea8957043a009410c80130262320c4aa82991ea51f5e10e833d071a0b923eac21d04360e0c93e42cd831a0b323e1d30512c91ebe10e821b070e49f23b1c66505011cd68008735099a13447bb4735a16a3dec273909a8e471e2485d46c9802a081409592ef278e02ac07d46758ede1d9c1bf889506c519ce00a885901624caa32cc01501ea53c232bc36306be18ae31f8e0a8b9709c414645c78df21c143c145b98376023497c45a9a3760f522cfd27b16b5163e1c481c48a4f1ddc3b4871689131b3430043cd806e040490f83d687973db44598dc31bed0f2601e807c878f005439887350c250ebe27284cf22150d9e27084df0996443a1a5cf1521ba06547c342cd843a086c39b836681d703741a080d30515009e00a81eb01ae036c0b88a0502d9008e19e91b8802b008c00a8936804703ac01380158c56005433780230b8e0d2c12e8e030b72005433785c70ca203ac16683c7079603d470e84830ea6404a1a5c0eb059a005433780230b8e0d2c12d828d051e0e0c07a8d04869716e400a866f0b8e194407582cd078e0f241e58da70b1e0e9c14a80f524724c142418753120a27c41bd85a884df08e4add402790d214dc01340cbac023a3200ac3af09120ebc00a86570b3e0d2c01383c91306231ca5e82871386256c0658659044209bc3fb8809276e272429389ce875f274c00a83af11b9005607083cd002900761a08294802b03ac00a801d01c201f416685cb004d195e48c89250913122401345c18f2a50d22cfc0270da203ac00e80150672320c2e0859f0c560b34b21899500f918ae01385370b9714d44e745c18b1e41922cfc3a70b3e50044e9459f804e03ac166853713a513e636484f88a8b1d4c241451d8d0a3a4a1a5c0272bc20d2c4e783cd804e0f34244c5370f8510f605080e8879b03ac0138537059a0a3c2c783a728010d2e1d7834b1232260c18f831b118648f44ba434b8696009c36883170b7217041d7891919060c948328975050e188c17a43af804e03ac03d853705990d2e013858f20ca320a17ac78d27c1097e3b8875481bf1b4418940bb87022b62013c2f50176009c1e483c704be01ec212860301be0d2c6f48df3120a07e446f88ff01d6172c2dc85c70b82248c1958e2929c50d2e102858f0696230a06fc25f01be2682013c25f01be268401380bb0b0a35fc17a825f11be03ac01185c707121fbc0c0825b0b1e236c21e89f912fa1a9c1939596804f02ec6f682f504be237c07584890cea23fc46d8905141e23bc21e817903ee162c013898d09f204d43eb402784be236c06f89a111be03ac1d788c3004e0c5c198897d0d4e565a013c0df04be26841d788c3004e0e1c28e402784be237c2e580270b720f1c00a83cd0d8204c44be83271095147606f825f1342349cb0a827120c9122612f89fe875f081c19a879307060ef205dc25f0176277a1a5d23d1ad50bd64e7825f8ce602ec4df85331b5502ee1a583af1352116406f83cb079a02ec12f89a110aa161c3f782f50046171c143825a886b11a42a2425f81760ebc12f83cb079a10d424484690a3a3cc43a6854589b23ce228ec545017512261e583c7086a0f3487b92b501760d2c12f80df11be009c00e8023002a1d3487f84dd1f1e04c4971923d11861e24b0289cb060e23da21ac3af106a02ec1a589a904be0f1c1e483cd08b6117c2a28f1d1e46121c4f684b1137227a205dc435075e0d2c22c8023078e00541e590fb09124ad49ec80bb1e6a116c7934489869626a44e789b104be283c4f88d83087b36ec503443584be158c2b2843d1362283a1d7c3af04be0f1c1e583cd21ea447421a84d3224a1d348904435878e0f2c1e690f509b244721d7c435106a10d412f84890b06151428e874d085e24041d789488a8b160c22c95288a3b0d2c4d4858311f6097c3a6893f075f028c1d74489a6b2) (ReplayFast.packedGroup 6 0x4cc98295d301d224c449c88df085e23349ec89411066158c2ba8b29128e131c65a826d127910be982839d8b7617240eb40e9918e04cc98295d301d2087410d927d018a08641ce899701463b8c3e0843d2c4a2644110849512fd0e76062824911b109b63a6842f263e430c21a90d481d309b407488c7043a086c93e80c5122a244c48588b9087a092498288da84db231c2dd85c902664c140ebc2890ca104ce074821d043649f40628021002622ec46080b9119103a6010801301c2235409981d7017203a448588c9018903a60628267051e21b4463879101d1075e46a80e1043a086c93e8021002602e43fc89308267005446a80e1043a086c93e85cd0b7600842e485c30026239421f853b017204cc498809d0c9a265c5948f152b3e3c4c8be845b1e1d04ce472843f11ce235446387eb02f2162c06281f7018e087410d927d073a04cc3d281d704da206c3fd8817125e58841d491d30eb60bc44524133843a086409985a3125e0c3418b83a910460cc43e989412a9624b22d1c135128a08242d1443f91ce231c3c888e90fd610fc4a347eb83ee0314063809d0fd523a63c8821d043649f421f899c84db0314063839d043a08643d281d710361fecb1083a90eb61e2418b826d053e2694124894e91cf038410e821b24fa26440628021002602e449988c98492232246ac8d511ce0dbc1ba893291cf087410d927d11aa10f44c848e5818a099c62a48df843a086c93e87c1087a48f449948c7918e252a46bd6af0189231e46b821d043649f40628249133d206610e821b24fa268c10c8fbb018a244c110897f118e20644d248dd918a24ba46ac21d043649f446a48d791ba235c10e821b24fa237c49948d7843a086c93e88d711ba264446fc43d1179237610e821b24fa235445e48dbaba6246c0518ef691af235c46cc3751179235e10e821b24fa22f41b687c1247a23ca46ad23d0f812326062826704360dd477b809d01462324326828e9087210ca1f48d3818a2346133828a919f04ec18a48b3843a08641d5831711662482466c0c504ce0a32463c21d0432231a465c1db0779231e19b829e918b087410c8d4a91870924489486d8d0a21b245ec21b1fa522de062821912fe08847dd48b591e2027446048b3863e49d44c548afa76a400244ad275122121b610c8c691d251f063e0886d12620df4478486d86e20dcc47147c1925a25c41ba88ea8ca70cc410e821924e90fe609e9688872f26cc21789aa818b0e5c0628920872f03141fc87c3043a086410d83970cc20a0414281e503d6194c43689ef129626dc0fd88950f822084b34899f06da0ea418b831f061a262a44ac21923fe1a14aef488781423baa436c3f9072e0a1c06288d88ca70fe41cb8287018a194c46c4869872227e23ecd6690725194e1fc87c3072e03144f784a30c9a27721cbc5c9072e21b22bbd04104323ffc11f8fc28917032485d439787f2122c2bb865310d21f641cb8877110e21342c4488786760d0419a8887111f181c82048878b9a08742dd85c90b86263c4a88c1b134a0dc483d4877840e49223ecc48b0ca621a42bb83b30fb121a606288d9018a0fe43e184a513dd1f6610e838d0e9e1f6440acfeb20860af47ff47d9818a25ea329c0c5142915de14a848b8aee0b341fc80d10ac20a0c06280470fb20e4c4db83f901a215843bb80c5043a086450a848b062e0c9418f830f12dd122e1fc8283091603442b0865304322054301960307f20a0c062940113991f662bc83f901a215843be83a50fb12056adf92b928e51f6605a81ff0306352407d457787f20a0c06289b707f203441418577016a07fc07d80210f8616ec00987d90ac61d84a0091768fb30fe414185770fb2205406283f90f8627bc05a80d103fe03ec01085c908ae158432980470b0a25ec3b0832525e640d424389cd082240b240ac0c507f20da41cb894b10230db44cf47d987f202d406881ff01f60a0ca0089d08aef0fe4062848b0aee1f6450a81f907f203442b080c5259a208c3e98a0d008e25ec90d89fc8fb303144814577818a26da0bdca0d1206159c4fe40c5818a4c140bd448b86d20e5c21e893311e60dd44c8443d887a238c1b78930887b0db41bd88f085e707ecae5417b85e60fe43cf817a872f087410d835f06c207943b88560869315fc9c942f387f2031494082f282f703140bd829485e705ec2dd85c30c461f0c0bd821901d2270448b88c513a21294add417b8432086c330828103ba4cda074c01b002621da062c3f90f86173401280210b92086410d8453102a21a442482850cc20a0406281e503ba07ac443817b01d222ec17980a3116a0d24462950d0aee234c264911d119e12c446a4349885e15dc46a42f3acfa3cbc21794bf11a903a62e4802108a6221c0bd967d01d224cc0508f2f085e52fc4d940e98b920084229821d043607ec179890b014203a43df87c1297e59a44238821123e244c21796670eb6122a179d67d05e60d2497185cd003616ec2e485c3002601f4312887b0142551a1a4d67d0f3617240108453003616ec10c801328a60f8403e880d23361c54add42f3843a006c10c8013062e0cac18f830d131e514c29a807d02e105ee10e82190436233449e89af03f6028421e83970f7e1f044088821297e59a44f589990b1605ec392966706da1f641a4878907520bcc4fa8317053e)))) (q (q (ReplayFast.packedGroup 6 0x549e0465b802a4f0a329c015278d174600a92ee8aef00548eb43a9802a48ba166c01525250a6600a865a8497005444e4223802a482a0e5c0150395030e00a80c2828700540a14211802a45aa0e9c01522d900a600a8028826700542e84107820e4a02052c47528bd008e0118133006703a406282670f59008e0998033004a0294191831f129e008c49940a5814a48f409940a5804a0294099803301d20da40628267051a24cc0e988e3008e07e41d4881f103620243f993b71c22251449e8c9d126904ce019802501d20da40628267125a0c6c108828d1266074c1c988e3059a07e44a383a90266208a108c033004a24b418d80a501d2087410c83b320ba0a641c189308067009410e8219125e00cc10840a5814a088a019c0250065088e0628221004a087410c892f042349d4012892d01d20da40628267062e0ecc19c828d1266253c0e987890726238c1d582cd1046251c099c7d303ae2502052c025018a0884019c653125d0096062826701d2088c1d9828d03a6008400980250c9a0302012c0c50446029419881331022009411082110fb601ec4c04025818a099c074822307660a34052881103a60b7416d802502ce031410e821904363ed47db8f4f1db63f347e38249006613a48d34025818a173410e802504321f6c43d914b0492092c7db8f4f1f9a0b348d384dd098e3f12111c133014a031410c822304423ee418f88111d2601ec91e89a68447087410c9275014a086c1088fd11022088a108c0c50492204a099c0a5018a099c07480210436004c145837f0f4a231405c8133044222fc4bf88ed0492027476e41338042004c05280c504ce0a2c3d280b901d20dfc10c821b1f6a3b6c12488b4814b031413380e90b9a087401285bb043602941d9828d0516074c1c982cd2cd21d3c32695d310b201ec0ad81672812131c1e589c4814b031413387f5051e1a142bb81330026006c10c8e9300fa087493a80e9014a1d3c38e821112de263c1948ccb20010846062821904423f2c7dc8fc70dd60c6c60d40a584323a4c10e92750b9a009429b852d083610549238211014a25bc194898e8feb031413385bb0b86081440b80f501e201ec3fa815d02a221241468623073e1fe441a81f49093205c03d88492bc203a410e81d305120e4c4b982cd0e9e1d4c0bd89b49093205c3fa815102ba01ec07880f5040a087410c927501d217342dd85c30c4a1fec3fc81f5106a074c144867f07261c8432687530dba502427e8501249602944c34835818a099c07480250b7600842e48013051a19441c793bf07061d4c0c7963f08e2154c92589fc8feb205c03d80f1040a031413380e90b9a087401285bb0b92170c41a86250e9e1fd414686510ea621243fd87f9076e48141c7873f0f0619b4436816d03c604f496b941f09921264238817b014a4144829904b1fe2460c7b1486d802652c2424c0e90b9a087410c92750b86004c3bc877b0dba04f4407816d034652c23fac07b043a086493a82890fe920d607488350d0a206241ac0e90b76170c31188198e9e1c7240bc0c504ce03a401285bb0432170c0098e930d0a0a343118621071e14dc098816e902703a41c3897e9023031413380e90d0a2af23edc2190436579474a424b91e2193405189968447086410d8810842303a4062821d0422086410d8fe11fa23ee477090051ff2092c111874f077e175c8038cf70d1a1f6a052c0c5043a086410d82211f723f2c7da8fb71f7a3efc7e2831b049609242eb85e9014920467da823f1fb91fee0038dcd047e36723fcc2191b3e364411f8dd08feb031410c8c47130208847dc47eb83ce37721d7c4e1075d1f062df8c988f4b0cec41a45a38bf6299a2a4c69d0a91162e0898a18897b0cd464b449582725a3a21fc6cb2cad10f608584bc8003000472f4435802a099c062928a885f57142e9439d8d2a312217cc39b05f10e5e2b58c3484db13a4af641d783f2552a0e9c0c503a6075caaa826d0492252a136c1d72aaa0874625899e83af03a41c788d283a703a41c780c504ce0a2c10e8c4b01d20e441c795551a1a25ec0748369018a267c4db89ef064a4c643fa87f31026206c45983a90eae4b92074c0c503a603a41368249117903a610e821b24fa03a448981d3118a22da074c8d301d2074c40c88cc81d3087410d927d01d255544cf41d381d2087410d927d256a09b440881d301d24ad44db41d383a603a40eb80b50739075e0e980e903ae0e5c2c293d10392216421a842f02b626ea21ac21d043649f44c9442f83ae09b41b689a6872f075c136821b01d24ad40e9821d24fa21241448811134d075e0e985bb0b9210bc0eb826d085e03a495a81d3043a086c93e80210b92233468684531fbe267c2e4802108a6031410d824906da3f541cb89ae885f03a40e9858527a201ec42c426d84da03a2069c0d30fc9074e06281d311a109b695a894a83a703a446b878f085e09b4485837103a6243a136c0e911ae1e3c21780c50432086c21a822104da0314110821d0432074c49682991f6d10d646e837103a623144b7442f91a6235c10e821b24fa031410c88c51262244c4bf822104db5894099c64d2cf903a6074821d043649f44788133117a031412488e28267087410d927d0f82087410d927d01d248f421e88f281d30054463821d043649f406285cd004a16ec2e485c30026) (q (ReplayFast.packedGroup 6 0x333a480c1cd023624049f48228920323fc0e6946d1202165c2c98191008607bc0f0817105be04c400f85e5121e1b042e284571209243e29f81cd0b221c2c6e880e316b6241e1208d18920314fca5348ff8a7e07342c893ef11fe1064071821f1202057c7498b5a920324040e688ff081a1df420c877901c6087c30088f327de179429f85910b2606440bd81ef03c2359c0b4949b120e191c09986b726d618b2483c1cd27de078447f841903de17944808169293607340f081ef02d20b74071821f0ef20c549f14901839a14dc47fd3ef0bca07bc2c8859503c245dc29c80430e1a05a2478cdff1c02121c6fe48639ba2038c9f994ba8a7f0734a368dbf11e607340c8886309ae132c269853f11e200446d4847f11fe013425791951c9a39642438e3a91e3135c269853f099623cc0c88863039a23c423f88ff009a12bc4808d7d1af6121c6bb4901a7d207bc0f08043251e04c416f817091ff357469d928f045123c62698da88a7f07343a781910ee607a42cb948919d64e141b28def1c3235cc6a694a904c20664af48dfa839b16542c98597039a592c9c2801f098614fc4788e6d09a638c2478c4d5120114fe479864d039a165c67581f30b2207846678db9116e29bc96c8ca0839b064447985910b26073429f890f0ace1934573486391fe159c2c885930b2e335a29fc1cd0a7e16442c9859710c6159c66b84a514ea32b447884871222135426584d31c8639e42068e3091e323cc72a890709d623c2431c1cd0a7e06442c885950b2623fc5718ae5158e12c448884871caa3924a3788629223244427084eb10c651bc7328e37081a389a488ce6d293a390a47fc5910b2e2b6a29fc53f1cae51bc730886389de359a29fc4d51cc107360c885911b6a2b7c3b9876b0ac61d542c888f30c9a339c5e4859319c614fc0e689110c5907362cb8591199e19541b4877d03e60e341c38c7f18d6073497a886317da121c12388fe920f23cc2b181f303c2354c24180fb032a1074026462d8b2230a20c8c191120e36d20c8c62d032216442c98c2919c6244629e890d81fe36fa316c90d09ae39f4316490f8c9a33c2483c9070ac607a40f088f9038524364838d66921307bc0f0870924f2107c0b4462d8ac607a40f08907038623cc6b384ef09da18b20c8c391032118b623f8e3081fb16542c980fd098618b2483c1910372241c0c881b9071e1d3c34281f303c2242414a80fb2802189a484c68503e61dac0f08779052a03ec0ae815b0e35241e2b18908920313ac71348f98b2e33aa478c47f1c41064647981e90ac607840e3847f08f20714a3785910b2606447228e231cae14f42698ce2832306440f4856311e64f440f081c528de071c326847f11f252bc4808e2b09a623c2480c8f30ac607840f481c50ee61dac3aa81c727a219342cb859127b6241c05b80af03e607bc384841f024a22d492048f98ac6145c6dc88f10996137c71348f18ed616442cb8ce711e2129466748f38b2223e44808c210ac607a443488f2920b24146da490b9b8a51c46b349058a7a36fa480c90501fe519448040ff8b2a164ca37947d174203fa482c8f30ac62412484c1e103d2070c6a0811b0099241e3b9876b0236013411494331a8124160f081e9282e51dc0e1490381ea00e4a2b807c9203164c6df8da91b1236d247fc281043e10ca47ec5c50b6e194247dc9bb2d3123e6a3288f908ba1184711946511f2119422e94171aa923e647c8e2108ce391247cce4508d6505c6a948f78092012c21948f5801a515a479c5910b2623cc56f8ad30aca2b92479c5910b2638d41cb8cbe91e329bc9dd8a2691df0ce43688c830e3e17d497491e702de45848f048ed86260c5419882b290a319ac2cb83a510a123a62ba92b6919758947dd4675865e19d4aac83110eca232a470c4a12c31235e343936691a7164c023878d0e561e0c461c6470c9e208a45cc09302c2554245bc4a519cd22563778c8322c905061648aa8817722dc0a0850e8067063439b92f106c619048e588548043008c0108033121d008646b802100460c5c4748895063a249c342871d0a6e245a010c0210046235c07480c50f1e234c1d980bb1216230c47640218042004c05c8023018a099c07488b912162384145809d07663b8244ac21d04322252476c21b1fa123ae7d5914d1f2923a63a780e891cf008c48e48e58046242a471c21102d5237e02f948091bb21240e1458f8302163a46dc1fd24d2070246cc2b322ad235610f92530bea038a468d01905863f8a466c0db00512326198934e918f0e440c1857d13f1231605894c4918307f40f181c1117f02ac0588210917b31ec8c686189177129451c48b78a1a4e0c36982b088e702340208473017a52e42f186351a1a194245ac5c30bea17cc031802891670224aae47e398ce186474846c98eee1da438c4611824a1b22307c0ad01f517b63f185ec8b4b18442d2860e8bef17dcb2341d583aa13e200ac0151a8522c600a8d0a913b005468b475f802a1d7a24dc015093521ee00a8b28889700542254521802a14820c5c0150315150e00a854290db00548f84849802a4caa41ac0152589208e00a966490370054b1d4817802a4bfa309c0150c25204e00a9592902300547e04099802a0262404c0152a751fe600a8e508feb005445847db802a525a039c01500e51eb600a948c8f4b) (ReplayFast.packedGroup 6 0x52da073c003062e13da033c003062e07bc0f081691a32000c12182ef0c06013c6e5811b009a35049b485911b52116465388630dce375a001cd9f01ce0fbc6a080031b52019c026811b0785000e1f78d411a32039c6cf804f1b96057c3058dd1000636bc02585af0bb218b63a68dd68c17057c6b383cf0c1516be2d780e508d245fa1e1c04f0786372a1f7c3ef1b7116460278dcb0b22164c3ef460b805636a42eb8ab51b7e51b4a3e8dd7042a366a2d7cd7d00562ad472b946d28fa398410a8e0087df23e46da804f1b964da42d78dd105de34646d4803107de116c2eb83d5105220ac3d187ff230a21fc31684a5090e182c48384328c5b34645f9943f0866365c371808b04ce4c9a302c5f5039916be6cf80e7009e372c240812287df175c177845b297623dc41491fd0f46241c1f784328247176c38a86850d061942073cdc51a32367c07381230b5e07bc0f0816b05be375a2d7c02b1836181401585910b2a15ee28c8c2c824716bc2bd86a502461816015862c8af7367c2bd80e7009e372c2c88593241204b42c394290c9a193c95184230be618820f9c5b70c41039e36f81f30e16039a091c1230c0a38c46c684cd28de39b2302c12309ca133c71f8d728b5f013c6e594292411039e015804f1b96375c07e92311ace51bc6df84cf112e36a49b480e683e707bc3b581e10ef21c5c96081f28af7367c01585910b2a57e4257c33f182d08562ec868a83d317cc21141918b7e1b0207fd47d1bd501aea3a8db480cf16442ca8715083214e2015c77d0b5e375c6d184af03d20b2c6cd8215121a15ec6d482cb1ace07a46cd84af00d603fc41487a300ce36442fa82fd24ae00aa07fc4af271e3822033c2cb00d624342cb802b0f8e06446d7402b9a3224342bd8da9006213641658d6703d2366c08580ff00560adc0278dcb0b2216549fe8d4112164e3c41887b900ce048466f457b8596359c257802b009e372c9b48d4102b6242c02684cf01cd12be0158d9e83d307a416082518b5e375a0f9c04f1b9651b42c885931ba2359c02680e31b7e057c6a08dc5283206ec6d48587099a056c22c8d19120e4f320f4c77d1b45019e02486e100cd039e68c8d41009e372c0f981e10b2e509c23784af1b7203ec6da8daf01ca039a035c90b005701ac01581e91ba208fc07141e980560c5c0f489090f4107a601585dd062e0adc0278dcb0f021dcc0f7876b03d21de434687512a620c44189869729521bbc46a813306ca1c2412888ee824336fc27a8432805723cc2bd810b00d60ca415b804f1b96375c1638da3037a013c6e585910b26161c09884590056010ca378dbf1bae36a409084d9273101ae15b804f1b9616442c986050b5e23cca37857b021636fc6eb8433058e368c0de87a102ba161c0988d1908b200ac021804b1b5201ac26c93ca8f4316bc479804f1b96375c1638da3037a15ec0858317056e07bc0f087a08af715ec6cd45af809e16ba302c317009e372c43986050ea223ce6eb82c91acd21ce0278dcb062e1de40f7821f06261a346eb82c70ea6368a3e5c03b02611e86098803b02e11df602787531b951a360278dcb22ca1d446cd82b91b451a2e161945a8c0b367c6b382c51b4515ee15e8dd68a7f17cc2054457a8ce38da1e6c38f05290efe2fa86228453522c22b41cd8d0a49020c8c4f5238d000e2ca85970826000a07ec68b0d1a03f46df417b8b2a164c6ff94671c910486344868b17a236fa07ed47d1b3501fe62991a8809f04840e6804f02ce03f40bd404f839a03f40718dd10c0a23fc70281cd01fa038c6e8853f11e6116402794a51a39013e07e8dd111fe38142eb83bf039a51b4706812101c6084c29f819128f205747038d6710e6013c01b8101079a20a43d0819500fe51ec6a3412181fa374411481210af634440e680fd0af6038c0f78dd103e607840f48e0f0c0b08fc488457b8af608a409081cd01fa374447f853f28da158c48886051b5236fc0ad8d6728720f32114c1cd01fa14fc35d862d0d6a51b40c885630b261d3c114936b284649944828adc8af703f40e6817b81c63744483891081fb03f448841218a7e52ca07ec1cd0bba23fc47985630efa07cc0f480fd043e05ec326864702421c2c3e5949b267e4b6c91e8901090634cc2bd490191e619343be81f303c2164c2cb94892c960a04307828e82f724040e685dd02421c2c3e586270d8248f4a00412181fa087c3bc81ef062614fc0e6876b0b2207843a783bd18fe367c192832b063e18b435d8c5081fb073429f85910b2606440bd88f30f021dcc3b581e101fa048448786bb0c5a1d3c32383bd113a31fc46a83251bb5243e0e685dd11e6244c479864d039a51b46f185970f8e378429f85910b2a189c20f94a31bcd04860e685dd11e61c2c32692731b2103f60e688f30f021dcc3b580fd1a36235409081cd0bba23cc48789138c9a49ca487c1cd03de0784a1b40fd839a07bc0f080fd286e07342ee8d9124e6240632688f281fb073438588f30ee61dac2ee87cb0d82193416f87812482235407e8d688f97073447985bf024319348f140fd839a1774385949b005e03f43a7936a81fb07342ee870b293603f447f853f11e6116409087cb105a19341e992731bbd23fe0f781e111fe2404487816a922314fc2c88b5a921f073447f853f28da16442ca8dbf1452528c6e248b7916e))) (q (ReplayFast.packedGroup 6 0x99c06283a5049e0d4c4d5c211024126a639d817a934f062c2af49a58a024a224d1c25d0b8a0ad231ec63d02f526862e286dc933f1bec383817a933b1b740bd499b8c6e04ca4ccc433164d265e1a98392932b0d4c4c9c0930b6126461a98120931f1cfc3a4817a931b1c04389817a931730dc18e8c7493130e941088908930f07740f5890b02d1142e02f850a930b17dc166497992f2261487886e921d5261637386eb21d9260e0fe81c09303208c38c497f81460284511497d829a0564090497baa023c0a4bcd09521261b94847429d8dce175414e49758eaa1dbc4b9c6010185195e045865704ad25c604a8dd292df022405c496d8bfa37924b5c21f000e10cc18487df026511ce2398cea88c3436423090c492d308e442481430241259e0f281dd038925963b787650e3106d60da81a90241141628285fd061614dc36e493992723d724b1c1fd101d118686c90dd08c2434a4b0c823044523563a1862c817b010423f80bc84d33f4c80a900d1fc6404480c84eb11aa45e4134495f8bae344a4aec161029e1a324adc161029e04824acd5390f59255e0a881630241255616490188b5316a467249538d1a02f24a8c3ad0475253e32e8834929b483438e894b8bc2208a4a4cef10dce3bca4a3c849024125160858028928703dc0778120928307940f58118927f08448da493d863a30f249dc73f08ad112e225855892730b2482149378eea157a49ac77b0eda1c6a499c0950122164248ac6c7122924c621982b08c4b46c464185f10c4924be3409542925b15543f5492ba25a420483a90db049a447a494c72b031d0f1e1d083c702f5249e3428626924b03c409049238fea029248fc189123b0614014450b8a164d6a48dc09508a91d7e0c1875e923313dcaab491584420c8c8cf49138ca603ea0dfc1ff02d623040df95b292230774980490f874604ec09048ef86721b4429b878d1a4a1c6c30b861b113a088c33288ee921b4bc462c490b824e04bc21a4909840a034409048d191a23d5a00ac0f1012e0054a434907831a48ca482c3312b2119d6151837f0ce924060c5812087bf4d7c1ef816a91ff082409e959491f310d414048f780ba0164090466383ca47cc8af8663093923ce2ea9170827f4ef409f84c891e349d474884c491bf12845e148d78b2606860d081208a574ca434a852b0d8101be289806f258d23562308df880cf0e941d18067000d22e645c88d51f5213ac7c848d589a613547cb48b9ab9e3ec2458c72d07061d52455c0dd245122660498120912f1b44a8341478db6051c0e78d230052194c0c4812091272c7c5848c1b06422c32001c00311bd17de00185f690e7000c45c48638006235a2e3c0030b8d213e00196769037000c68347df800634b22a8c0030aa11f460018c848f6b000c6b247a18006355a3c1c00311611e0600191988efb000c6b147798006213a3b9c00317e1074600181d08ed7000cb54472180065752388c0032ce51b8e00192008dc3000cb2246af8006206a346c0032ad51a2e00196748c5b000cb35460b800659222d7c00322a516ae00192b28b2f000ca964595800659ea2c9c0032961164600191aa8aef000c9bc44f7800651aa22bc003293d10e600187208867000c98d43ef80064e8a1f6c0030aed0446001811087a7000c98e427f800609fa1e1c00311550eb6001925285df000c8c8425180061c42111c003044507d600191a283c3000c8e841d78006224a0cec003231d05ee00187828243000c0fa40ff83f20dbc1d6819c81fb07e41bc87d103ad038e0fe949302d902960019675299d01ae411871a809f46349ae404d8006086439c87430c8e494c099402b8c6e096432092ce800703fc1f78597000600ac035804d0f8e0f0c6dc8469006a013c6e58593014a038c6d78dc5288e36d41e984f50106121c41487a3230a0fa42d5843880d703f403540ff8056359a07ec02b1ace000c0ae80e380560f0ca2384cd1b8901ae6a083c300d61764128406b91f200ac6dc83c30006038c6e88d6705de51bc0358db507a220a43d180fd0866121c1f4812102ba371207ec3c31b72038c6e8802b00d60f44415887f10521e8c47c8db505de359c0018ce51b5e51e46e28cbd0f69038e2cb80030f8e23e46dc83c301c601540358daf1b6a0f442438829230a50fc44c8d9681c7165c00187c71b2236bc47c8db9078601ac6da83d123763392015c2511b720f0c01580e308b6078407f817a81c70f0c2ec803709e20f5c41491850f46165c00180e30f8e36e40278dcb0b26115c07f8dfd014a05ec1f68ce501fa36646ec4457a30a1e8c2cb800301c61f1c6dc804f1b9616542c9829728ce38dc052817b07da339407e8d991bc50fb66dc85950b2605eca1f88f1090e115a07fc215078500ae1e185d9005503f607f8df081c7013c6e5947501c500ae0158ab481c736d46dc83c3006e374403583ed10521e8c001804f1b96038c6728daf28f2371431683c3006e374403583ed105a221401580fd0d5d038e1e180371ba201ac1f6882d110a175c01580e314d2375c07e86b080d736e41e1845b009e01ac6e543ef82ba000a1e1c003009e372cb168da883df4e9466441e1809e51d46e540e78b7e16dc3114067988a08845f3400380060c5c0f781e102e234640278dcb00ce37440738d67288e4a3c6d4862d006200ac26c85d92922) (q (ReplayFast.packedGroup 6 0x963a993d90049326e3a993d90e7e1924321802b193647b443180251045326e32486430e9e00ac3ca868500f6313c64b8822989f1c645f3c1671a5500ae326802a93bb0a8c4ee402b851200ac3a993d913e60096012892080571d4c9ec873f0c861e3c015868517ce313c6328343070e0e4416d941717db08148f695b310b203ec0b5857719a2145c296855f18d656eca998bed1933331465f856715a531ae6358be316a131ae5928b5b16ce2d840ea8b2c98cb314ca0b95b298a751dc93f4c4f98662f9a5f6c46b08ba55b47424be78d0a1e3c143875327b21cfc3a782050056326404d895127222f9c2158c5306864a8c0a98387072200143468943087631140c78cb50aa62cd4add95330196313c65f8c6b17da0884233824920ad2cd659a8b5116b615ac5424b35966a2db45968a850f12576a629c02b0d0a109404d878f0e7e1d4c324864318a632d432f8d0d07e6373c73995d3000a49a48ce81330d3205ea629c09b000a311621282051a0e00342e7800297cf1a143c7828719324e4439f820512a2026c3a993d90056314c1a183870722011caab95d3000a2874a5e8ceb168656ec6228c9b18ca2f9c1108249194d314e342802b0ea64f6439f878f050e314c5a14c998d0a1e3c143875327b21cfc3218205005647b442c80fb02e615dc0678cd10abe341c64c834307222d0ca998cad158e15a46474c9998a63262683c4250bee559264ccc47101a2cea5f1cb670ad22a12491c789060d173ea6c8858895b22cc42c402b805601ec64b89f28057193403d8c97050e01ec9af802b00e203c407c86870cfe1d4c39f84ad143a52f46e9945f003e0254948880f141512b69af8da5000e019c002846d08d2396a033cb3b19322f8a015c0f500ee1a1414382890cfe1a1c07c80f100560264038823300f61d4c39f93d900ce059c2e784ad0a71173e3fd8b42895b19243218a1d0e22346409940678ea64f6439f874f01ea01dc14382890cfe1a1c07c80f1196a00ac04c8071046601ec33780e100ce101462384ad124657e46e044adabf2173c256815b1089019e04c8d07101e019c5a14d078c92190c343867f03ce341c68dc711270e04ca015c071046601ec03b94030c6e2ca465d8ce50b221d3c3a9802b014a311c4068844806f00dc76644ada0e642a485284ad2159346636b86009a2f1b5c4e74d13847e3ef2688c8392c4d342e88690af08d23c22683c6870cfe079c3f585f7059a1b4c20549f387461a1c33f864313e52c7e1d0812091272c7c4494d05807e164a678c5bd19cd27ae67383ed13d6102a673c05f027a102a65ed5b3068608140b58cbd01f5339612d8093101d338e7658ea099af117c2564cbd824e010c3294cbb843601c40a781210ef2024c48e4aa980f6311a409c25b0126255a0a0caa9102500be0178140994f4164243905a895b121c2569691287d32768068085201518be059862e910303dc4a180030b4518be0568210810b18bc04284871102339264cc2211881325e012891699130844014819d02d9321659d8c6f063e320c6204c7f8c7e05ea50bc3a106ae285a634c21b02960674021812100c6024c0144c67a09a090c7534bf5846a08cc2d994408aab078c28a8555098d224e4498c1b06562fd262ac2590b7a18fc62a817a86b30d641724c5584b21de42e2813d0db9314e74987fb075a08d2625d591018131262f886dc987b08ac0144c3780c6212261ac62d08660baa616c6430c92030c4f849f98f2a1cfc324898d1445254610f800712a2537c4fc4bf3935e0c425f8c9af25f52fa60f581dd1222107c0b64bd1808658f2594c09329a916be93491670b5d01fe278807e961b024c12e4ae38bb6194249dc93b24812af622b91e2955300fc0b746f38f0e1bca53ac0b3015a2042538c62d0d8129a64db8fb08b5f17d42d74809825e2022533c6370e9e208c3a4871a916700fc4594a658eee1da438d49aba04232ec26c90448e630e840bd81e10e6103ce07680f30072196c05589aa932326443bc4a29a1321b9c8834a2390461c5a50ec78f141a05ea50dc45b1e69286694b87190da208ea436c0ab10d9285e090810f1261285699386372a2e21ca060c68d0181284e3278647135d283e001840a941b17dc20486d30599282e34592469413110c3f24a0787224cf2502c73f1365280e28584910241225e3cc88969403000c20449ff8c5a1b042d986dc8b3f167c5b649fd91ee08ca4fdc1ff038527e61d685ae8e971d043a542ef8f1e27dc39f82ee93ef198413380c5074a27d6321878f13e7192439f89f1935e05ea4f7c04707250b0e8038fe105863d524f6c52d095127ae296816a93d30e940bd86db138d279e13380c5034e02c44c449e58da20ccc17a49e38f1a16524efc66104ce03141d28795104605ea4eec33125f5276e1d6823893b305ec1d689af0471275e182817a8177472c05d49d589da22e24e9c8b909e22afa398c7310265274662686d7026524f649e8c888eb33d843ac904e939f0fdc30049cd8cc2099c06283a50c9225824e5c89d0d9127261038592938f0e942fb91f8934316f44d049c58d16270e08892468e971d2c0bd49c19e0e1b9478549bf937e13b427790a2937f427c27890bc937b13ac7bf49b989e213bc88849b789ce13a42719116936717dc20349b187261d244989668935f1b6436a8132935b) (ReplayFast.packedGroup 6 0x202e4058e1085eb20d436682f490df005447289f2837f0054472886f0512248c0df80150ea64f645d843c7843e08d41d6c007075906fe34292e3078e0e1c19882dd10de057c0b38205037e1e3c00a88e505120a1c32686430ea61cfc5f6809b12a2505c0028c4510c6261434c8b3501962f22437c3c7037e0a2419f8701072619fc21c43c7837e00544728289078e248c342838706620b6c00a81bf27ae1e3c32686430ea61cfc5d893d700f62fb4215842910de488ca5c8cb511010f1e19f839307420f1c33f86430e9e27e24c2c78f130a52f249bc43f0f1e01ec4c28428837f00544728289072206fc491c9f3068506fe0df85372aaa184600a8bb0837f005447281bf01ea196c0ad965c837f06fc0dc81a30c22052c8f684f683c316f42e286dd03c124660d38942837f08140b581bf117e524a37fc5f714010f1e3ca86810dfe0f1a422c42919ce05aa339cc5b06ea2aea264d10321f63c9a230c96125050056326801487f7247c4ab426981d2071c0e4803b1091073e0f3893682873f4c771900f2016335c80640f79dde09847ed402b8c22531200ac0f7282e0052012c0e90ce6071200ac0f71866005442c80f70bc600ac1d186870cfe1a141438025051203a40398643185a26bc21c88630f424c3c39c872b27b2050c0e794771d3a09a41bb837106fa2ab2134cc07102608c61ba8a9e839f017430089cf081a17042cf8d3a828734b464c901480e703a40ff80732852070207bc02b07460054343867f0d0a009414480e90c86192461689af0872218c3d0872b27b2073c73980f71686323c2308b97015602c40a189430ce608c4add84c92a6503de01583a30c8600940748649135e218c39581cf1ce603bc07b867f0f424f6414384390d0e30b400a86850512109463d83fb04d22acc05580b11a851326233845d203509a6230960316a1073e0128685002a0a1c33f8643005603a432489af08724c3c1d187a127b2218c395828910b2073c5a1805d18f652f4a2f8c8f1a524f3c5cb41cf802a009434282870cfe190c01580e90c9226bc21c930f07461e849ec88630e561a1c61684251a3231eca2f805d10722d4202ed6032b625794130956c805700ac619802b002a1a141438025051203a4632809b272201744228e93160a2cec0e780050f65073e5988c47168e1e2455481ce80bb00941438c65272200ac343821f046608d461f8007002e006402e89192aae16fc1d685fd297a374c45981a903064ad439c928d0aaa0bac2648c171ab609a469a4845804a0a1c632939100560a244228b051676248c5988b470f122aa4595824906da3f4a554c7ef25e22a041838b40924755245a14845804a1a1400a828718ca4e44324864300561a1c33f828901d22aa41d087ef08721cb4155923725e210ec4e888230866519c45987dd019632944228c711586248c64f4c65840a190c0158015050e00948f6885901f627f494d8cd11a9a232a0e7c1cf16552aa601580150d0a00941449603172e4ad4afd8c72918b0bac07cc4c5079500ae00a802b2ca647b2015c01501f2319401280e901f2081400a91e925c61a14143842b084a145c63d8e93118a1cb4395873d005603bc256927f118231aa256c4ad12f900ae2158517040a47a401548c581d21a1c33f817b0bee0b3434d862d22ae0b9458d40f98c920054012828901d203e45548343118a1ce462a815f05d620cc008928c918b009414480e9002a03e455483430c92190c97182050d0e19fc342817b13a232b40af94171a8e20cc42c80fb0b7e00444628cd10c5254542c38bec995b009414480e918ab505c65e4aa9840a14dca0b94772b6605aa07cd2e3040a0054343867f0d0a0a1c0128289198a10ac21292a30686145c2968c7b1a8e17ec2fb84390f421ce439582eb251a03e40154a9d86b6044c15a481386da0dec54e47b38c92190c34386851046260439c8862839f0db4adc412986ca0614498836081f304a421d402b81d201cc6359533195a326200ac6870cfe0a1c01280e901f203d4078807100ee01ec6a486430c92073c00a83a30276243c61689af17e21fd42df91c30872218c8d893150e7231ec176815d0f66352a00ac07b26be03d414380151b4a00ac69e4015839e190c6a4807b26be03c407a80f90d0e19fc1438025051203a465d925d002a204c62a8ce505560d5c50b85912a3a2aa4967880d014a1cd46454cbb839e352407a802505122aa46a041cf8c92190c6a4807b01e203d407c867f050e0094074816727ae32ec69d8d27135e0cc421c81cf2bf132ee03b94031975349e07a8025050e4f7446580e901f203c4038807700f64d7c321814f1a4e353641c80669a8f1924343867f01d2030c166817b0d365672693cd271a8e04826a5c02527ae57e469d4d4980f64d7c343867f0d0a0a1c01280e90c8619244118c4f0e7216540bd8d479b4a00ac00247378e6e54526a1c3a3028600a40908113062935067708fd104c23fda69dce1b202500ae01580069a5b3b8c807846b2029349e0c5891a9a23007c6e94839907234447724d2388b63cda68ec2eb274e0ad268cc3f3297922064408862998b01ec29b842a995b56eca998ca788d6119c7724a0f90b247b40b98a0e993711ac22e84671e3d00ae6db846900cd009601587950d0a1d3c32186491936026c33f80251446260429b8d6f13f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fe20f9c5bf03e52d5e269913e957f2afc01442f58f1a0bd245dcb6b11762d5a5c9c7f909392e4659d8c930c0e32425c7cad50c0e2b5a5bac5e10e861f7c3284b73a1da3e2c27790e8966b011c4c74a9d9fca3d6415f900893cf076c0e048ef874623ba026c64f009900be26e802e91db04ec476402783ba009a3b5c0870ed5150e07485428d5f07f43574813aa6a0ddc40949b989d226e24e6c6431399256605589e6921319f44ac48c181d22302307c0cd0c1d126e106849a83531a7c0d447dd8d2e1f72482c3a5121123a609d890491631e4c45845b98f2223a223bc4770b71041e29281068b471a7c54e4145882e051202fc05f0b452cae2a3846f0b6a115400f85b7098d2bee3248643002a008409943ad843e0eb255fc185255d19c63c386708a9704542a54a8f83fa59022cbc6310b2d021683b911b20de44cc042912a94d3137c53449b7951e26dc6814a8fa22244542778f9290e7023c4394a6989ca29a249cc9391ffd2a2e84c8f7909e242ca511c2e90b160bb250dc0e90ba2260a4eacbf304320c324e9c4c922423cf423191028993326c26449d189ae2754887498b8b7a005c8f34817aa62205a49ac98b063255d23fdcd0b0ff611ac77f492392c2227449a486f913a1c6a42ec113024120c60748652903f1e5438c480b827a4e043bd8d1a8ff7342c84f40ff8f1203fa3ded47f2025112e345844a83a7074c28843b18762489232ccabf13a64a1c45c461182221f42264c4c921f6286a166c6490f1e0b340618c4c89f327440bd44bf9956081447b890923cd1146174838705690ec63b789d085eb208c51182898e7205ea143c329126e2e920d4c351055d051e04a8450814f2cd40b6407391ee479a015c69505d5005600a82870512029c1b4807315e606a40158a7b06de0de45788aed0c86051a015c3a306d2239417a802b15da0604aa241a9802a0a240398af315de1e3c58093d927ae552447485830a2e14a45818afb15fe29ec57e8789064207e427c9553076101ce00a828900e64f5c2998b9f00e64f5c9ec8533014e0da400a88e5097e06a43fd8073002a23943de84be83530e8c01586110352216225fc07327ae14a428b95490a661e6c00a8289050e21bcaaa84be8c23081407a807100ee05742a144bf91d212fc3c48a9303f20ec440f885d17562e3c5d684f9175d12fe5bb8bcb179e2e4c5e98221254e13e2015c2050276243c27b894301e200aa17ac13b0cb22412039c289002a2e8c3428072854718b499f414785460aaa039c611014e005425f892305ea12fc49b8147014e00541438d0d00e614b45ba8b8917ae2f245e68bc306d61a9c3c48b9b27621fbc44d82472bb912fe0a382f5002a239414482870c9a192432184bf151621bc405852d16ea2a5c5eb8b91179a07e43c48830951701ec09d8331135e46c46298a0198f61092405c07b1b8210ac2149417140112fe03d82f5040a029c1b4801511ca0a241438d0d097e04b4296918910de202a0a3c01517620bd45458517040a00544728289050e01ec215842918f63a4c5478343027605ac0218131160a00640a34a8f802a2394144833118a92a2e28b801500e62ec249bc3250656306a039c07b00e610aa25fc2050cb204b4460816a85eb1a1400a80a71656239417a84bf0ff72dfc1bc8a9285eb0cfc17a44bf9656005447287fb067e2e2429b80a7002a2394143837906d62a2c54784bf0e5a24da595c01517623314039c07b014e0da40394a9f8e5605ea491cb8906f22a5a405cb75179a2e445e1822110164eda418c22129ae0ec23dec79b27b20e8c0238c2d0db21e8226dcea709b641320dfc1ff016a03ea039d41710b201ca053c0a7002a2bd4053801512462c02053c68516561a140534143921e044c93a40a780f62a7c00a82892c9a01ec07a8143037e005414380e121163bf484980a7210a254497485b307c5029e23480350bae33dc41887bd014e512404190710c82422259ac70905d92cae0df814315751fee3fd87b295773fdc80b82431d3525467fb8fbb047e405a0a1c68502862a7c18b8289050e00544a8821f18f652f455d495192a206fcb0141438d0a050a582cbc917ae14645e64a01840a56cc42c80fb02d6000c066812f825e049c014414392a206fc50084252c0636841029417297a06fc143866f01c2216407d88f7019a479c6e385bd0c9a114c0a14a01850e06fc4a88a00828f0e8c0a34abb976a2e7c5b98ba90f1238448f783aa92a3059c4a84ab380f62ec2554c111098d2a7e00a9549153e14dc5d84a9faa9200545548a9f0c3a2ec254fc1bf050e005454f8bb0955301ecaa486108f4b06143d24a9f8852280663d960293f3243ca709274847b001c6ce823d1a29261648780950f4921be75e8ba5063e2e4a1fdc3a107f506fe342886f037d248e29993d68b9f26bc30041bf8c9a06fc4918985139e0a1c00a8a01037e248c4c289cf050e005410292e30b9e2c024e7c41b2c5526163268015037e26144e78af5050e27e410685ce93f326140df8287002a2c0410285cf9d261fec11989fd001a173a4e7c985037e0a1c00a842518f64b8c4e74985930a1d4c9ec498580f61842491c64d12464f5c0df8287002a26144fc8a0197ea3a4c57a49f9885231ec4e7ce931601261603d935e92472544215892292a301ec491d3d70c2122060b488bf2b65) (q (ReplayFast.packedGroup 6 0xa5424a9243027604f4b36883f050254bc61c85df084520fe3428da1052a081424a8d5302de0aa41f680fa8f67354c103893a8d672d1c590831d161d0aa60ee928481330aa46a986b30132347c9138e930f660a5424a878d18991ece01187b2847b1e342bb4099855202646a985db0d0a08f43118e1719551ace1548d532442081c8ea87990d66489c2bb8e928d67354c04c82a9109a191634295ad1a99183e53285dd2a850aa641f828b0c1e09e40118d53055204ec1169243052a18163438c2c855302645d892211aa60264302883f0516183c13b8c67124e09e413886450552005425f85b30b7a16fc2fe8651131e013491b8abb0d66362454c42a98c8a48846a980990c0a20fc145860f04ee319c493827105523b8435990050e9e401c372922a8c8b48840b78d530132181441f828b0c1e09dc6338927004600fc3228015097e26240568c808c8b20fc3078c3f0c0a319c14582790046026414a80bf0d0e1914325880b2bf124de49b8c7506523022493c9632bf120fe6a99221040e47540b8860f13fa53ac13c85fd0fcf263c924460f9d26181604c892683d320fca1f40998c0a07a46a99221013212fc2ff842881330264145860504f207a46a982950d0e262a302c1e91d250a1e49b828716f907a60f485f52442354c25f80990fce18140f4c09903d212543fc41e9813205bc14580231aa607a430e82952486081406881370c1e010cad9802907da02b46bd92a914c9183e04c802303d2187414a828b01a2186c30b8d95248604f41028a0f0283183c0a041e9813205bc1458d5303d2177c34282952a5e490c10280d12b660fb46bd41e983d207323fcc6850529023630d820702e204e48ea966d0c2e18743cc884d026e07ac8f5816f07da05040dc87f9051e0234365871b05c2453a3fcc1b9026e07ac140914f05c2299204ccd5502de081c0b88da70086369430d861d00462134b468a67282e0262046c08d0ff254fa6d3cda50c36081c0b8813923aa59b430e80230f3221340f58d530e9e299c532871b05023454365828f0c6a1fe402f842284a7094c1404da59b4235568ea8d549b4705ec22b866c9b43081c6a98685127724ec9244d9f8f1a36766268d7a9b3724b40904d9988ae04ca507ca0f0845365e0dc80be86273a4420194950bf60c4a6cad3eb2a560a0250fc0a30142287a47dc8fb0529364633582589b1b39dc8804d8b9d6e42b478380e51465319e63390009317005401084290bfe30b461f467589b600545198a81013a3bb212cc0dd0501095e138885b051619d412c898b04ad362637486eb20a9216e138885a9b0f05ec2fb86dc9b07005c0c788f69aff0dfc14193fa9a5b0a3c696828a9afb35ec3cc8d2d077a36541474d7b85160a5406882809af34e6c1474d7783d249026b9c1dd0ec535be27284e71f0508567c090a1217e085483c4d6b8436299a359cabb1dc209847e846ad90ba0ad233bc357031d169e35985a70d59123633b9187091935a608594fc938327047864d67852a26ec05f4d6583b6492414a4d6393760a526aec5e111fa1b026adc68315c5355e13a95668ff31fe40694d55a6a63a4a111c6f70445143e8d28c3f0a1a143c2fe94ea9aa70e7c146423d847a0a262ee87030dee550c1444d478f32351a6a6c5db0c46352e2f8898e9a93044c1b24d478f2a0a526a0c79d15b134f642e82b29a5b082c3cc83bc9a1734ec92e8e7720791fee3fd8d0b213134a62538a4e9a4f1fe424b4cbb9db6064c7a7491d86c20d8c127891c91d74e6c149428d874a0a2e146828a900b1b4465d458da29a2014271858c900b453440288ea94d329a44db4d23a466463265dc3a919753366acb8cc28bdb13d42f64cb5996a350a64ecfd3193a3eea662c4a72b312d4e66c8a5293a757ccafe44c98992274c6628b529a37133c2748f5e913f227c8a184d11f65227e26784e91f4d1f9e30e8294872f0e5c56f4245848a181c3f3889f0de5308e2508c229a3316f492b87629a2b176c30b89609a1b178c30a4cbb9976088a43dc63910f60fcc656428d802a0a3265ac01f196a0482681c4cf1e4523466ad88d099cf11a46914ce598720a0266dc7430e7227c266bc66b2b0533466d8918c987330e4ac14cc588da58a24f3c1e313cd06de8c69288835706dc0d5812092771d2449d476d8e76115a38bc77b0eda1c5a65ec1b3034e048242ec10f10b9274668b80c29173197430046598cb222e427789d097672bd45da8607176532ee1168488996b0c540c49484995b18e4227492d925a1842655c78d08ad326eac08697163f044c0878b1f055d306660d8b0f0c0e3062648c78d0e312a7e3c98a9e8c7b54e431646398c7218f2635c0f90eb131968f187930e72115a62ec54902312d4e790846521e92d265a48b53094a28d262dccdb202d31566189687149d314e1608fea88c744142319122989b16544ed4c45887e0ea417a4c078446263c0744bf59eba410c62e901c97e718fc31d899e8cf719ec68d4ba9975219025f6c78d13012eb65d68ae293e30e8c4f84bd3a1ba3cf40c98f9c88c7118c79f4bcf9e92064c7d5454d8a9a05ea5e6c59715c52f2e1ab945505692ebe36c92e8975b16f42da862297534e6c3d54ba5a2263eb42789146806f00d401b4ba394c232e42528cc6957f03a404b8abf24651d963b787650e2d2e6e3bb87710d46) (ReplayFast.packedGroup 6 0x1b947784b33806a3baa58fcc5320852b9e809904f05823fba56dcae71456129456d4a278ede1ddc3bd84f8923718d448d4989963e0ac24c3d39b187e36424a7cd91187e35d249bc4d522112436486940c926b17dc09947ab8f563082494d0151eae0654771402b98b200ac26346b38d66403a3d5cd2918611cde8078bf50d67410c1658f5c8c8b4d0c2c3459b8f8a30fc21045839d02090c7784287850e310228ec5d124a106b60d68952863b08d41d6872d06390e162d985bd0b7e1eec5f8431d843e001c11a823313fa0eb400b801912510b9e1219050851b005401082e70f2a1a144a788350c92190c24489810e9e258c426828c85cf0c7400a802113760b9c32486431666224c00a831d03fa19341c2812b0d0a02340a68d5312a63a4c49b831d070a02344dd8d530a390e1618e81fd24d20e14b2d88da870b0c74a0a81fd24d2244440786851d260e14988831d05ce00540fe8911282a49a440786851d260e1493183892cc61d3c32689bb126a0f4c33f8a26870b160c2be874d0e42212c5ad42e78f1e0c7400a802107225644474812d24c6236c0f68137015e1d3439e82e70b360e1433f87728a3b0a2c1acc1250256069421a897c863b0d6428e831d002a008432486431666311a1acc64d0c920d6432280150042190c599851d063a2ffc33f8b230992224c1c3923316a50d6600a80210c92190c599851d063a224c3228015004219243218b330c9a147418e8bff1646132434284250cfe1e3c6a9828b12c6261c3aa83592465191600a80210c92190c599851d063a224c3a992e30c9a147434285870c8a197c21283f305162bec4c3918d269a48ca322d2e30c9a02342c3851d0a5a1cf43a9878f0d0a0a9c6a9828b0cfe261c68380170b610a9e978934d0f56063442982a70e6d147618e86850a7e48f4749851d0d664b8c322451da4ea46c436a8d6909790c7628e8c6717fe1a146a9828b0c9a2624330878f126e317c40686490c861e845ce8d59175217ec18e4c6797fe1a1429f8e930c9a317a4c4c0150cde262262fc753126d315e523809f152d3036530809d15a5262657b89bf13112ffe00a933c927b354c4be4321927a306c606832117fd314609e87108edb1db425d4c4195e62c0c1938aec927b24f418c832718ad30b66208c6f0642324a599c9af236103fe56080ff18c121561d08a0b10a924d6ae389391635226649a8b32811f023c44c4b339666306a5a9c28b130f261c1404b3397ee0c846044b218022534253cc32906363142057c0b7015e084251bc09d146d29ce0a68a678d1a4dc252fc10b0dc525fe4bf922c805f1b9c2ea802e948300445054a398a02361a4bfc97f1481289e12c828a8aa313f42a84a1fa48e212a39dc73b0b8d253e00a8021129d166e2cd94ca926f1fec49b49bf943e2a0c04e8a34937b26fc7bb89bd1f05283ea028c7f1a6526264c48f0a93ff024422a4937802a19bc49b8a3513fe26240728eb3199a3aba4c4ce831dfe00c44c48ef493ff3ae40728f0a93e7024409049898bd626224c5cb3315060dec57b49899e16257c77f496391aa1ce42fb8afa926f3ad4858909920be333478146018c021cc21e9c3d316a1114622882ec911b223484e48199836146458b47c1906600443e846ef8d16130233aca6f14e6146453c443185ca10c4176459b807e0bb22bdcb5318f1125649b8b31161e0c9c5a34427983615ec61443d399a628e21d8c0191b050c7662f83d324650c4e18980a30142289a189cacd013a297a106c7910ea6166a0efc20d2c1d0236508808c82831864189409990ba0ac2046c08d013220640a08495002a023404c871d0bc2489c68f831d03be03a417a878d0c6e36720a0c08d01321c742f08d1f063a077c01082f50c860a5204cc09916020c7414583b1248604ec04c813d0b3e0c74046816f04ce03140a094770856311c8004141840a0aa407d820502810ec618e81df055202640b79221084e0c7414a83b10e921cfc010831d011a077c04c816f0c86192432680bf28ee27cc010867f09f219d21d8c31d03be0aa404c816f24420ec4213d16112c604b42cf889320010ec618e8295084e04ec010808d03be02640b786430c9219344d789d5017e51dc8d886ef0762167c2158d3b04e2342a213c31d052a109c010831d011a077c04c816f0c9a02fca3b83b10ceb167c2158c471b150ec632694770f1e192432183b10ee2197c14c875508561f042c343b189f20ec4393872b24bd109e18e808d03be02640b784270529111e09e84f90cf61ddc22392bc884f178439c87430042190c32680bf28ee19fc31684f915f6167c6c383ad084e19d247dcafb05290c764dd8877011a20640b791eb23aa081c04681df0552026491e859f0b26010c2158b4716422c3c18e9000907f010c2c94645964a2db418e8b1a8c1f27fc0bd453f840e1e741de4171827a4e0c9c38238811b20fc342808d02de05c49219203007e24ecb0f918d01a634b43a78a64811b0234342883f055247140b8c5db0552008414a828f040e475442681710e9e299c09c8a652cda0a02046c83f011a548424a966d040a077c0b782a907da1a1429f860f0c8a35f229fc08d092a490c09e853f282e108a046c685107e00840ef829511f621340468644927706e407488be924f086c11141df83be07b40b8483f85521a143138da10516))) (q (ReplayFast.packedGroup 6 0x59c0af828f040e0e7c296853304e611d42c2873d0af246340db8b571a0e109400b80190006130c0c78e011c060d5c4688c5513a6381653e8b149c07255402e88ba9c0311343598b889bff21dc14a4a09874a008435988d12396196445b866b01ba21745044dfda62e071c0bf85b0916f22dc5374df78cd628266fb8a089bf722142d34bf59a762fd26fcc2c729a6455a0dbd213036d37de1fa8db4889b2f542268a4681ef03dc80a4ab186da2ac20cbccc50332065c7674dd19dae3d3426e8f449b9b243431b95229a933a4c45d4af186e62bc268ec849038d2ab61be881306e22ab2668c2b11a920aba5e9c39f0c8e097c3c989d086970d2c5e94cc59eea42440ca8efc84e709cc613d23d052909666d88258948b027c52242ab8c6e0aac9874b0b813e2bda53ecdcd084928e69d78d1c929f518c05f87ef056921166688d9089cf1d1c39e8a390f4109ce1398d5b052a51dc951887684e7309c1398cc5052a081c19a828f1422139a3bfca7d15da0dd458544e79ab6320427385e30ca24fac4198635129e01e442244e78f56306c6ad903d203a1dfc2738c2884e723f446882c7052a0e7c1038335051e044c1398098984f320447e85330a5a309c14a839f0f26081c43b828f066a1b743ef86510bc630a44e984c1138609ec54f4c27990223f446882c71ba2054c14a8793066a1b746134d65a48e1962662cd6502da081c14a44c798b213042638ca904ee0442613c39f051e0ee433580dd1989300631b930f2a2e0264155411385620abc08992368463204c600823116f9302e04e8b80860f2a945c28c2b183e302c613878b060d28860508a2084fb09f4a8b49f3923627cc2b74c2f985e30a26fac14f00f2254a6f9c1fd11a20b1c15882b305fe0c043f781810f6a4e440e2827d0f4130de5c489559dd63f5c130900e91e745648b18c37038d0b2e37388f284b3517c2b7866b04b2005c11c42c785960b1c4aa8f56858f0b1c1628f6685973fdc80382cb1ea937c603c8def80ea00a2513c767144d33ce7ff9043058e403a500ca011d252ba6574856919e537b689a91370dd21bac89d4deb875225ac47c4de9894224e2514ca29220924de3bb88f89033206449b4de790ba0ab26f2d0132a3e3d82629cc532c05378e74380a91d8937860fb84a7013e48ea6efcebb01ca3c5a6eed1f925120a026edc011008656aa3bfcf9b1f421b947cf41f183e21dfc3f24dd9a31a0a4a6ebc3f30cce125a225c1b1084e24aa0e7c5bf039e112a094c6330742464c09483a306021f7a661c519198507b64e881ed281e14426eac7e50932199c2044dc19b8213bc26a8f989ba312843594dcd987e56ea6e5c0550791372686d90df0dca43826e3c4d109d2439a1a5cda106953716104853302d5370e6e0912f09ba3e726e0cfa12262135c89c4dbf9f56451426e913c922f008c48b4ba397460d0a6ddcbdb161e08845fb475d8eba409c2ea90249b3713fc27e8d9a9b7304540144db7840209a26dac8cd093936be1d082ac941300a44668a089b5b17ec9964dab9946181c6524da98e7a1d1c27c85f70f992ff63638bfc85833fb416090489b4f0cfc8a745218a424e026d2c2ad0d3e0d926d0c19703323b4255ec7390e862af2484c9090f4132be1d087470b0e10cc4294c8d991e32bc2538a5a93a3274427c4ac5958a2b04645856719192b165628c9f0ad22b0a562c5650ad62b126cec74d24d508ae11583429b2734244688c128a9b16642a641b7836e109209fc5bf28ce04fa6c5c4c5075e0baa388c21f000e16fca7b87109afb057c1754d7783fa17444714ae58e8618f4360436f980630241b78aa0872f2b941cb4ba3935e233a250c4a1174535d60f281dd038135a60488dd29aab0bfc1808cc586b61fac0904c7d85963d92629cc5f0582314c7db82411fe529de15f8f5c94d7129463e44a1998a29ac2508a76896712cc5a84d299a5205ea466c0d711992abe02c849c86d70dac557446da03a11b477547bb8d661eec0d84d4d893a035c2b7425f8ed2097a688c85d0ee50e663b3839897eb2fd480948cf919e0d0a612d5b528bd2f7e26092471a2253ea288ca270a21245658a8c2517be30ac48a8bfa963f52dc2ec929c83632c7c80741a5836206940904bd99d1a57fc5ec8f6a9a5b234460b4d29875a19b2685c5f10f4124563c3891499a735dc2154237987e08dc4f84c99a1fa117c7944b5788ae490258ccd0b19a52c5e34f93a086b704841ad8d3c961313ec37749d18ee2274249bcb0916222c2c58b8b190aca0752269c93709a62d5a1d7c68b249d0d9e1b383ae96af407c8134937a0a659bc811436786ce2d5c275893696af0d9c5ab9114985f30bc6104397872e3262685cd0b09be13848664d0ba1da13ac8644cab827a144433dc7671955144e10f8c3f000e144c3b3867a8d3b4bc462c869c875f364c1d79117099a4502669d0e921de1394865469d86c20d7c34e94f298ff0cc463f82ea95cb32642b2856b15c9333642c89fc98cf51446334cab8ede1ddc27c4c7f85a2243432c492d98f608d44fe961b0bfa078c0f2892d0a2930be2b28c2e98eb2c9c158813702d5319e11a89fd0b460eb25f0c11517c1317e756905504823f32269c4eb09a64122629cead05823a5a5ffcbff18830abca9c884e97ff0d9409481e52a7202625fad0451fb240cc1268fee96a7) (q (ReplayFast.packedGroup 6 0xb3c0d3890f055d250603084032af216f412e89408c77081400a833505060eec31d4a6b9842308c61840c19aa60302529cc732a7a2b1a33bc0930ced28c6a828c16938f31f462f463b8c76168c5ff4993932603ea4d6d5c31961264e068828a926b369463a49318bc64faa112c22500d9237e5de88df17a918ee090885d0c75240604c951719a123b67f58a77201d1e960c487a4918b0e8c65a411983d60464466488f813a293243dd1cd0602214a05dd3830175173e32486430b9e18123e6c46908ce3bba3b2cbdf18491cde64086dd16e913ee27d86588e2f2d4c779452794a629ac64344e7804200a454f80b8887f36bc49841ad97062e045b88b87263e2dea0b2c0bf007e06b209fc13f02ca187414a8341027d059609f802102ca178438687070df61ce421f84211aa60fc63ef893482cb04fc29b87170a4e1d9419c8341067e4a8c21584210b3605840a7807500f20a5414587951ada170446289c705021b2c67d80990fca26b455f413f87e204fc3a1873902ca50ac5ab416587e2178439c8743027e059401082951aa60a3c03a81670676108436085c50c5a111c66b416587e204fc0b28c65052905961f885e1027e334ca4d81650a5a057c6ce87430e721d343a784251aa60a54147833b066a271c3608c3f073a23f446a84590cd6139c39b88bb153a3a8c7e1924b27991cde53e924b116d139e21283e71836315453e8b1d1462326458943f1827e139c43d807902b60fc42ed9241242607cc20b952f0be2354c14a828f0f420eec19a82531162472447643f1827e21ec0b3815b142201e403a84e7004210846a98295051e0ecc1dd833504e630fc323864f0f9a49b41f88bd31956274409985850902373413a86891c0e255446887371636223c5c547cd8c9e10840108cd71202030c3e693350ea9240661f85fb0bee094c3968d7111db213c710894090f704fc669829507662822273c13f03db0cec14a413f8cfe1a143438d53027e178432689630c2a059c212413f8cfe07b40108d53027e0ecc4fa8342827f1a146a9813f03da193432486430f1e008427389d11b02105402b8e1f25c6058403c8df50a8621ec1a18ba3135e27c407c84390f421cac5cc8397202921ee09f864d00421e3c321864903da1a142738d81082a387c6fa816100ae01e42a1814f25c6354c4e88285066a28544768755073222c4393872b109e21ec37788d117e923b639e87a11b52161c6c386990a362402273c6851aa604fc324805512da218c7388d80827f19fc09f873f03da1924321878f004227c49f1413f804204fc33f86430c92289c3c78d530d0a218c2128e7113a104fe33f864d0c92190c3c780211aa61a14215842525c605940af84e7135e27c430284390e4e1cac738813f11da21eca3193af1325139e0f686850856057c0b292e31aa61e3c1a1828509ce2bec219868b11a2274c61444e7884a10ac3c785bf0bf6139c600825302261bbc70148c798a62e220f6c685118e1924321878f0042108421583310b3607b41c3838d0e7e231433f894f9aa613e2462c057196e354c1458e21138e0a020f6c8c708560cc42cd92a30c92190c3c7802105d6231433f81ec918b231c951842b05d60cc421080570c9a1e3c65b88c51b5a10e46a98e21186a1e84431894f24d607243958bc9072e03da463c1670d0a19fc6a9864d0c861e3c21292e30a5a057c19d8331051630fc4638387140e1cfc167898f008a2ce46c386991281231e2128331187e057c0a981650a5a231c42289f3161223d4a3182eb251a341a584cb091326072461a84e69327161c32c84c9197d231e198872b118e361c3aa89c7195e0a044c9877c9c472c1481e4e2190e616c270fc685254538764e98b849673265459c877c9c371a2c6c34df582c2026c0028df497eb109c5fa46d98db2074264cc787091931961cf8c6494ff0df41b88a7e88c732642314e198fbe34a21c2d2e9070a4f72707c89d10460742667c40d093109361268f1894df29bc2518cce9c1b208c40f4e05a1da438c26e8f8a99cf08fc8204c9999ce3262700cfff1d46090c8204c6985ce3aa24a0c281128223e24a6c685129929a65348df922ae0e842194bcb81222e4a126cefb1df23d0c1268f32953f212408c4605874618122d7d2eb0b5d29a69cb82c6859708fc16549eb8a2e29a21acc3a506b1163628b858c8c77024c5e540db81b64d5a129c39f153d035606a825284fb18ec13e4945843a25124cdc21b13352786010801513c1101e4f58406941b056c6344461ab5a11824b4c7671419155610c8968895b057425640a7867e029a0ffc76f0aa900960ff8024930b08144c245afa82a16ba50ad403142925ae10e896a91af00fc46b4d65ac165822627c78d189d27261cf89c894071dec5014a07802a281a504c52d0a6609cc700848108fe11e46a9828f052a46341038dff02be054c0b3833b066a06dc5048b211c0e1acc8078e0514fa30a40f98d649c0b22c43bf4a0988f2463423f8481004202dc0e28a0903ca21240c18c550e42018c32c84131c09380629982731c0211ec206847104be125c14a887702be0cec0e48e070d6638261a58aa69c0f113445b8adb19ea3154353837d023a3e32700c52d0a660a541cf8dff02be0cec19a83bb1c02097c1cc88b1153e1bbc4278e038cb223446144e01852a37fc19d83bb066a) (ReplayFast.packedGroup 6 0x81400a8099097a0a2c0ef81b723ee0c1473984790a9e154c5ba8e0283bf0a2c0749417013600143468d7b262636443b487710cd230e4a7a84c519d60034aab8cfd0ab2063c10b864f1bd502660ea815f02a605d429b852d069e505c212809b000a03bc1028015187e0d0c14180990bc22ab439c874d073a526c23c83610ab2077c3bf9533249633a42ad84fd170a0dd4602455b95c22a6c56e860720d614f483444fd97920df456f41dfac0604469258b5a81330d0c1dd8283069e03bc1028015282e109461f809b000a02640ef88fd13862624468927d13a638746028b15154a0dd4b0140998132234461489d302221ee21a7d417084a026c002894301de0ecc137833113f109be16783b307260d0c3a4873f069e1e120bac1d5282e026c0af8005002a13f40ba833106760a2c4c38b4304de12046508c7f0d6e0134023417589fa05d419a83390ab505d627e81d5282e026c0af800502a6250c0778205002a19b4386834102ea305a336c4fd03aa505c04d8005040a14e41a18283077624b42d1cb430cda580a27ec1d5282e026c00281531286081434682cf0b460cfc1988539130e33ac59a8387008e1cfc3a984fd12da1564ad345a3859e0ecc0ea8153128603bc3a983930e921cfc0c6834f0b460d0c3c2c9d72625168e3a7820502be505c077852f0e42196465041df88f2553c3f2417582ea026c18b88d11312168c47e84810eaa1e140ef47d790322c523d8c52d0b9a239c3eb89c30f611f8e10c806100510e86212820522ce05a409c828b187e339213ec1d501de08141c983a10fc608148b3816904fa04e42df9565130e0a2a3bfc77f14fe2bc453d49f9868630fc02349d5aafa27e2404cb951011234e98388030b7629d2404c0150516099c4c380c514ea57445c3471198f6586c1e3871103fd1f9e10c838711a6360a3f1c14d11ad1c3e2f285228d3b49f45cb466d953a305a2adc343182e156c17e8a9d17b9156e00a927d172e26b480b41df958e294c08e8ca083ab08140ea81df01f6034414584bfa42a1d4c45141d583aa081407d80d102e647b40ef80150bb612fc14592412a5e352c92444bf8bb61bf438787df097e17bc145898f109912fe3368c0683ab081407d80d1019a4c9c10280fb01a2033c06681df2b6649fc0b991ed10b20a2c25f852d247a156c2f1804303aa25144ea455b884a5594ac185fb0fcd0756ad9927f1d2614b429b820501f6033c06696932852010c4a2830d040a03ecad9927f01a247b442c851715ca45bc2ad88b116b62d845428b2516ce2cb42b381d4897f077c10280fb01a20a2c06784bf0a722f643cc8a19171512fe0ef95b324fe081407d80d10516033c066817323da216462f8b4300463a4c40489fd097e46bc45687e30b7e042ca7e869c98bf520c28087e693ab08144fe84bf0b7a2752620c0150c4d30f6ab895429863024c10d8353132e234c0c74c23812a114a600c7090c4d2f662f08d530e0a1be43a787390fbe03a44268e0f05152e3663490028aaf155c22a49098e921cfc4c782791a51220e7488c830a710c96192831b1719011e00a923d008e35ea3dcc9c32a72282a3d8c0cb00d918fe6a9923d1b3d06462d9819084fb459c93489890fb1067e39594fa80db3dac4258e8d2bfe01b43d887b90ffe220c5ec82cb05e2067a0efc20502be054c6a989090a5214d407d899303be0cd41dd8c012a2e09f42de85c50c7e2672600c20513260ecc074833511460cec6e28859002a4fe40228913260a23f42ba81131cfd061613380c50309242610289090676264a112d5ff1d1a032c1128f6a9347024c42e835713452426600874d18022fe41d98283066a354c0a9820512121de401985870e7a191c31495c0921330045fc83bb07660a0c1a083351aa6057c102801510b205cc4fe9237188223440748b891636305c02e852d03e631244844c0197f20a0c1a08d5318022b9600a85e124062b92600cbf905060cd46a98205199a2fe41418205180203ec066932698032fe41dd83b306820cd46a9815f040a005407d8173019a097c5ff8c2311a2305c5358c010a5a506c0f98c4904a61d82611c25f1162213a600cb1b00ba2e225ffc95506961acc5464bf9840a264a4ebc27913ad150604983570a8234f204cc85d013118f631e932497eb56ec5a149f9aa9a350a34dc33524ea46c43b3869b13f20ef25efcb432ba256ea55bd587156d2f76b018b42973f2e645498379173d2f569268b9697330ddc1be8ab6972b49a41cf8205050627f45c5ce9316852e1e7008b4284df3204aab95d104dd2e0e3138893200a3fdc54f8bb2926f24dc8d84b7b8c4e2e44591807e81330264a9c843e96e303c44ab4b538ea6132204bcdd5012e261a4d6c9ad16852ce6164945880ff428485f90b700fe3e02080c23f0dce3f3203fc10100fd2c4e1c9828b0f4a099c0624b098e7e156255fccdd202d2a465c08b1117ba2fe411088ca828f153c0a34373972a0dcc5484185830a0d0a3d4c5c51b0d006e00d840884534b741408d912af106262ec87a8822b0454114418587260d4c0c28189069e30f49894aad91fa1cda54fcaad04612a76563837d176108a604a8553045119de1d1890f10ba19da53ec71d14fa305ca7f8cb10dd6332a53ec71d196229de6879000859f0ecc14541e78f6a0b3c0e281e702fa34f419882b4859f)))) (q (q (ReplayFast.packedGroup 6 0xfb468282572afa25f40af82570116355ca029663132a0d5c22282e50d6e0c52003c1d5000a50140778205002a001c09e852d0a52203c93f94ed009e0cec19a83b310b6168a027c0151686172c4ca804183be580a003c04f03aa00140458d57280a086c102801500b6459c4088041000e0a0c705862b01fa14d429b8781172903f62e285bd0d061b74212817b0f3e14e2003c1d5000a022c10d805b14ea355c02785d3002a001c29a85372ba2172cae38b42800f0754002821b00b629d41029167280a005407e800705da0b8c34b8736800f03f40ea80050116086c02d88110082013c53a8ba9040a05a409b926922ce50140778015027209c444981b70a66310474985b9000d06de4498539084a07cc4e1933f1bf2287c43383068273382c32b85c5131103f60ea80050116086c02d88110082013c53a820522ce355c2e9801501fa14cc09c874f016504e66208015113216e42e58e93000d03f602d800503aa022c10d88110082013c29c842514ea00546ad405b83aa00140458d57280a03bc3be827d00b60cd414183a11342382a02dc1d5000a022c6ab80ef280a1df413e8205132a03f48c489a300b608148c4801505d656749df873680b700140ea808b1aae013c10280ef280a1df413e805b132a03f48c489a3002a14e421281f31afa31243a183f081fb08140ea80ef000a022c6ab94050efa09f402d8995002a03842a080fd0a6653b409c828b0b960d3c13387670daa16844e1874d11a20894609413983aa03bc002808b1aae50143be827d068503f610281d5000a5014077877d0a82022c6ab827d00b6013c10d80150a72109434185cb0bb62e8a02dd41703a9013e0ea8005009e14bc280813d24fe03bca028205101e265402d80fd2312268c09c40fd81de5014102880f0a8232a407e4139a80a086c1ae82ea81fb0e841a1404f81fa0754002808b1aae501410d80ef040a013c8b3816924d229d409c840306c214cc29b841304ce0a0c1388e93036e0d4c1aa958f062a0d321aac20501c22d6c9268c9b098a08921a9d23304ba1f9467841b79d2608140b4813722ce355c1aa81b706a60d3412e85c508a10d4e3a286b71b0d06de1028169026e459c00a889316b606dc47e8a1e836f1d14307404f83aa00140458d57280a03bc3be827d009e0cd414183bb1c1618ac3d4404f83aa00140458d5701de50143be827d02a603f410281b708260d4c0279189134608148c482eb280a567418ac7390e86361a027c20501de016ca02821b0a820d0c18a93bd0516284c04595572aca013c483884486a750140458353132e2ca491991890b7a17143f2956513861b7400c839c836f0754002808b1aae03bca02877d04fa06da07ec40d01f909bea0286f90e0a09bc2e34403827a04e409b940501164b74a4a85030a160d8402788450b7e48cc92393c9239a15343c6853887e309bc3f543a18116355c14183bb0c561faa1cec3530e9648cca27818e86c350140458e0b26ba16f4203435dab3a1afc39c874307e10d3e2a088ce836f08140db853884fb50143808713131a09be1ae8a0e836f4cdc2dc95571b6206da07ec1d5000a022c6ab9405043603bca5c80411006234c3f282110b6616d42f2877d1a66382c4138b2906ba0d5c48e8283131a0bacabe8343119e1b6c2014005802a001429985350c4e03f2114cc7118862b0cac68ca481fb00140ea820501fa00fc0a69337018106de6ea840481fb0014299852903aa03bc10280151aa6505c98288fd13864d843a6875301fa547416389d3182503f610281d5000a14a429980fd1aa64c1400a85b9085e4d843a9874d01de23f44e18c810876555ca0b831702a61df4346818f24fa2fac023863b000e274cb018c1317322eaa003c007161d03f6077801504520a2c45195c12aae320420440b3988e0adc17682e906d213144258b7b18e2328c056c8e11929001e5988a81167e03f45a0400583aa03bc1028015000e176c002803f029a354c0ce868d116a490429b8622800b001c0ea8015016602b438a80052426011a059cd5b0a6e2eb2056c01514ea02b404dc5370b1100160ea80070132026c00285db0c0603bc28b8205002a054ca7681230e2a1df4346852d082602cc2408621242607cc036952f04de17c44ea89c31312196414088d1036d02b61028015015a02cc53a8ad10b86188a10bd50305d906de48a8c1a81331064b27406d802a07cc2ee933f24e6011a003c09900da21dc003852d0a6e354c04c81d5282e03bc102801505160e8401f8d052c3e06da036c00701320754a0b80ef042e0a0c500806d007e48f44e4406da37208148b381d5282e10941418c7b0a5a354c077801501c21d3c1c18de70f6229d447e89c300da2d6a10bc0070a5a14dc04c81d5282e03bc00a828b074209f46e781b7836e011a003c007013221dc5a18abb03bf2ec4639837b158d001e6a981d501de085c102814d0d1a00fc0ce84ad03be026417080070d9248f46a98015051635ec2b087e70051001e0ef82171aa6075407784ad0a72001c02342178132075410291671011077e6a9809903aa03bc1028d0522ce05a493495d9026e2f643648b951aa626c40bac2c7182d001e10f800704322cd4323864f0cf502660ea941702ea14dc212809906620cec4fc409983aa057c0a981750a6e14b41a79417084a026c002894301de) (q (ReplayFast.packedGroup 6 0x2eac5618ca301fa32946218c71193e318c64a92c90f1600041cd86c70e4a19544544355800a0104038807700f6056c0a3814f04de241413380c506621e940ea80d10316013cb1e83ca809f053c03d8205009e1c842df869929b509be0a3818586760a2a0a3c041028e061400280d1029e241413380c50f4a0ce41a08393040a379c698815b00f634b4383826f1a32178439c8e0e84df024c5f9825c830b01040a78147120a099c06287a500ee01c4068807b000a081400a8283030a0d0c5cb826f06aa1d0c2f0873913ae365450988c486ab053c0ad807b040a005468483e30b6e013c69e8e0511a2306444f426f81fa405a0a3c04101ea051c1a0828a828f01040a7815b00f601dc0028205028e079414583bb059e245c19a92050f4a1de46f38bb11a7657e4b1e826f0bc21ce436085c5088d09be4688d9315420dd4601422580f6530c2d9807b28ba530caa085bd0b7e013c6554147808208140a7892480830014046820504de0cec4c99417044a03a4102826f0676264c198833f028e00141aa814b007e0b7c09382d10ca60484b588005002a2d0c02085cb187e328434e9013163257e42a5850e86ab001411280e9040a09bc19d899306620cfc0a3801527a605ac911862f2d6257e45a1836109b62e5c2e594e4844b0814137833b13260cc419f8147000a00541b482db05ba4f4c0b5828b04ce031431793072d6257e44d6822484df0d5c0a38005040a0d741aa8335068248141a7826e86ab0d74102834f06ba0d5c0748147000a081400a816b244604dc09d862f068634c45a1836117aa4a341aa43618516580c80785cb130e57421aec357028e0014102899301f60cd49028283019e08cc2d14357876608141a983930e5a0d3c1aac0052d6208140a3801527a605ac911813b06860a2c48b878d0c5e15dc37f939b17bd0d4e1d98992869f03bc6824147800a10aca0b8146869b109c26d4147800a10ac1028015132605cc07d95b310b20cec19a834105060ecc1dd92ed13fa051c18d863d085603a4902834d1a7601742cf94772852178c5e9434d918e2c021a3c95508950c6ea8b8cff0ef10c5609e804f19dd09560f183930fb21ae4692821b1046095464443079a02340a13ec6270dee17743819543135105d6926817484df4f4c0b58c172bf204dc6f287dd0f7908a62fb8408815b328c63880ad191508965d28228836f32a49de840a82eb0dbc55b837906d5051e9768c7502161714a8b8934814f127c02dc0950aae1faa003c5c30b76188a002c005000e016c29a8ab280b7001407880051aa6001c03d8015192e016c42680a70dfa039c3d6898e82870c6c62140a7800e016c10280051aa605443cc852f00f614d464b87f50e42050c03b807107f605740b3963d17b257fc36488971a2206dca7f8c2880b708140028d53000e054403d8535192e01dc03883fb02ba059c02d87090dfa051c0538174828f27bc4c7405b800a01ec64b807700e20fec02d4143800a354c0a887f5028e050a0dbc6c91a220ba20a3c00502ce001c29a8bd9109a180c03d80150d92313c69f85d30ea6230c1cb95d1207d050e002807700e20fec301805b800a354c4ab800702ba059c03d805b2b9214d40ae816717b205d202dc78d1aa6081458989ef0d760ba44f28d10800f001c00a800500f605440b38077040a03c46a9814311ca1fd402d921511462eac29487211766189c0ae963d0ea257fa02dc005000e050c078828b1aa6255c07a805b093601ec00a8bb30c4e4efc9b0883d028e118c5d34143800a001c0b38143036e0a0c90a879f11464ba43a083ac836f0054002807b00e201dc0b3815d0c4e001c07a8d5301e2255c0a1821907f606dc29492dd105e174c9df9361107a2e440a38838836f4d843a9951d153e405a0a1c00700b6228c00281670ea6485207ecdab167d016e0028d5301e205440b38077040a0a2c13380c50fea016c18681430cee24da02dc0150a2e001403d816700ee01c4078828b04ce03141fd80070a5206dc02d82051aa605443fa872102ba03f43a6936081fb212c32c88930b320bb417489ef1a21016e59f8b971b5608a2003c00500f6059c0a8853900b603c49ef821900e21fd40038239187e16fc2fe804f0a29001e9ef821900f608148d7800710ba261445e405b800a01ec48b800501ea016c0788d5312ae059c03d888302ba054403b8071040a0fec07e8225040a005403d80772c7a274c0278be1068e23f207ec0051aa6081407a807700e201ec07883fb12ae14e40ae81672c7a03f4112c74f249103f600a8627040a2cfc6d580fd0b7e16dc36988fd018646e492487531bce120c5f086a281fb288c4c494ff1825016e002816700f6220c28b801500b61a946588c73158e07e46b286f110d6570c3638b2480b70014145807700e201ec0788267018a0fec0ea8d5312ae14e40ae8167002a03f42df86d3298657bc35082e900b50756691898681fb01ec00a80fc836f001403b807100f603c41458267018a0fec6a9895702ba059c00a93ef22ee16dc07eca2300b72c4c5c1404f840a1fd45544007908246ba002c20503aa03bc0029405000e057c682804f0a5e14b42948c4104ae2e2a027c20503aa03bc0029405000e34144be819d095a057c0458d5704ae013c1378c8313460b94a028d7f1861013e003814d03aa0014a0280ef040a) (ReplayFast.packedGroup 6 0x48448b865a803700040128041025a03f4000804111d204b40128205002a0cec5fc80b1016a02ac98380970036054c02780e901de250c14587b5036a05f40c18849187e211419d833f062e01fc05687dd005625042948bde815b05d432c85290985025e020833b000204b45fc8025016a4c1c18b8015009e2304077894305161ed40da817d03064e6c03f802b249501fe5d58c7118c60db4056404f80820cec000804717f101060128001040a025c02780410256049405980fe80830004928816f0082170c281404f812e00940008205009e04ac092814b00fe03fe0b995411225013e04b80250002081400a804f016202d4055801b02a603fc07481850e1a4ad429c80ef1286140443687b5036a05f40309485119e0a0c0a1418581fe03a410280250002013c05880970156006c0a980ef12861ed40da817d030621240c2852f06820ce4261828b1bce07544a04185800202c40558205003602d498392b502eb14e427d8ca082870a2c451853907fe2f7a07fc205004a000402780b1012e02ac08d801a812f0094000820501fe02c404b80fd0223049405940fd922e010204bc00101fe02ac05a80b1012e049449d88b32382057c27b80e91aed025e04b802501fe0004102815302861c3495a8539022203a4077886d01fa55f20a1c153004a03fc0008205028605d429a833901de1ed46f38d2c82eb050c074800101fe054c01280b101de250c0da817d109255f40b583350506228c1dd87110a7105ae115828a8287000407f811b82a62462088c919000103fe0128001040a03ecad980cd019e03fc48b851c81ff000410280fb019a216406783531435006e47193d30b86006a07ec19101fa0a0c11540fd85160cd411a40d180ba2d0a042c1bd10620692012c001040a009429b8097025a04ac09280b3000214dc04b812502564b8410280851225025e000820502de05ac46095b3008f25641674025800208140128047025a04ac0928097016724ec03f4097840a56cc4899295010b008c4904047804a000410280e102de24440b48041037e03ec4608013043216ec10e895910661ec41c5828a804b00041028025025a057c0a5812b024a10a4023807f91ae47044184047800208140b980fb10b2244c06680cf1436086410e83b3036e0d0a012c04f282e013c0778001015602c4212842b02a61df43da817d0fc60094b318046804b1094000804f01de10ac0a98cbd036a00941fa80ab01621df40be87e3030627b42618533016a005403f8335155a23f46f98a6b185e40fa03fc07f11be29ac69b957306ee580a03fd5bb0221013e000820501f60d4c6ba404180020814440400583523172000cd53040a0054000804101a2013c03b807b0c4e01fc2c986bb00820344102804f00ee01c40028267018a01fc0ad8c890b22164c0498001002a01ec3138a651c2e18fa03fc0410002013c00280d104ce031400a807b0c4e039c18a8205138634c49f4828900fd013e0028041040a023400080d101f6013c0ce803f0296369c34688b50399013e00a800100820814002808d04ce031406880fb02d618bc5e640418002081400a804100ee01ec9758627009e0524145884d01e226440238592809f0004020804f000a08140b6813d002a01ec0f586271a620a2c42680e713864fa413e807f87963282027c0010082005403d804e808300140468001008201fc00a965f040a53a41a7899280ff001400a816f009f53a41454041800a02340008005040a00540c280410bbe103c14583bb059e0cd41a0920501d248fc0f986832a5e202c99f8c75009e05ac41f92ab075e0794077831b08b20d7c03f94292d26021458284270b3e03dc64e82c109962aaa042cd3b15ce02141268a8d0332404a03fc1f3267e5a341a3404fab6618bca034041800a108c00085f305160d040e64001808201dc03d963d000a013c0ba8355000a010403f814902860344102807100ee013c13380c51912206c8c6822500f61dac2c887a50fea046c0ba8283002a000415284c7115a1e9403d8b9702360014b5895f913563282000c001188e203407f84830a961d34446407f828605d41418205008201c40688077000a013c13380c51912007c03d801502da232409e809706aa311c03f94610e6a03f4802407f988e0adc17482dd0166131407e845900fd05d6102804100e2050c0688077000a013c13380c5191201ec2c9816d03c604ec14182151a62489c38e8b43193609540ba823d12a10856002820502da04ec09e801f01a20054449820d28c25ac4186420d82da04ec09e81e3003e08544c482ad098a1a7c127830d041a0d920a1c143247a0a2a1aac6bb0e390b7607c82e882870104027807b000a081416e816d028607ac09d83e327ea16dc4c4828b240a29f216ec04100ee081407885928287010403d804f000a08140b68137027a04ec16e8d310e3a5184145884d061a0d5459f814318250d5669087510b190c3639a8ca085bb0014102816d02764f7409e8137002a01ec1459205182e57e416e8c6b28c2348216ecb3f14f22cfc5f280fd1a9e310a137c30d175e4bea07fcc6f19262b1407f4215842a306407e90011ade34d20a3cb0d0501013e00a804100f6051c19f83310676053c137890500ee01c413380c503161e940ea8001000a0344112804f165e2e5c1aa82dd2d6257e44d690ea8003))) (q (ReplayFast.packedGroup 6 0x3ce05f92b5191d019e1cf8067035248545e680f3202d06a6646895481e721345c84067873e32041b68283179a405c5c88067066e08d4465406780ce0cdc5c840eb9de23f74130901681a7354c94d82712766216c14580930606083205acdd70b660f8c0d486670fca035c24b85fb01a607c42de85b3016a4e2c0798650816b02d433387e5092e17cc0f885c30b7a16cc34380eb12c638321fec39703cd06a633384970802034c3f280d703ca17ec0f8918d051e218c32691b70e7e286a05ac667092e0ff42fd840101a6375c0f8918d016a11446c7816702b60a2c1d9828f05ba1e840d4445188a2199c3f281eb03ba079424b83fd01a6375c0f884628937292c04e8aa088c716ac01d853902d9114633380d3231a0a3c33384970fca07742fd81f10f361e842d040b58cce16f432080b4889709b46df442d807203d42164447871a1d2439f8391070e0a544f7878116ad111647e9463187602fa21dc419011910be3028c3e88474ad405f44098f0209440464407850a0cd49ee44058bb6523c685861e81630eb40584403a35e25ac74843ff86d236840e4811a87f74a2418743f58ece1dbc3bb8224837706ec9aa43f1a82e04fa10ac3ed15b235043b4821487db0a54145866105010f7605d84c4879707f4000802113064ebc6f89222878b07f40008021038a0724911808902fa00e46f743a1909a0a521cecbbd148e128c5e1439b80020a421c9c3dd05190e2e11f8fbe86ef344c7fc4375a99a18221b6c79306d90dce2f1842a86df52847fd436d84160ef21b5c7171dd90d8665d8fba835710cc0d5435f9ffe3fe401a835e851318d4144435fa00a3fec7dc8ffd0bae16a21aec2c718350d5e11c85bf0d590d563b78767075a0262180c767060210fa1a9c53f051d0d3e9138d1f18990d1e0f5816512a600e4976431b9a9a517a18ac47118650c365208832860f19ec286430583de15ec19583d285ff077497342dd977657e2160d1a9059237ec41642898bc611c4328427d8002105c965426980aa363a11ec1590479099602a8219007203d40ad814f02c225742738db9024109563688c90849f00040928b20847b0004539423180020a3a115c337051501f6000807c812b02544ab4229807220ec8d688750b55089e27c8228844b05ec2e39349039508760fe8720843704941e2421591f20a3a00dc01b0241084607488f282830504456420d87720482102ca451771025e04b87e8835334ec0d441e7a0063f2482841bf9b12332a0dbd24706cd06d65748cc8828f07940c08146835735544c441a9839201ec08d41a79efa3ebc7d6871d28b106863c785dd0e72190c33e88d51b31061630a83dc82eb23442134173813a09920a1c0010529046e54b879125022a4a08cc6351abd04465b5878716d903fe993805c81fb354c31c8da281f72994a9740f38f42120a078c28b059e26ea077c78d1186191c43740ed85aa45ca067c21b0422097412d84350f69033652e809d159102d6a8b87e4816700040f640b19c2a2abc11d40ad8022006403e40ab83ca046204dcec901523a2204cc3050469025e39983071e55021647b896c80ff2b9c5bf406980d21edc5e3407b80f63b545e7407b9f163c640ca90e880e331c41bd8ac280db1d2439f864709f1013e6e08dc2808f0bf44c4404185fe1504090402590262a7c1b98230803713fc4e140078bd6089a002c5070bf61a6436e40019aa6000410280050162001c0968110800f01040008005015602c4003804701d203cc4084007808200940008005015602c400d8015000e24fa023c0050002069c02380ed12ad011e00080050082006c01280ab01620054003881080830094002801b0002081400a965f009e011c0ad81251276470446b80e90081011e0278001000a02ac0588205008e03a407988e2809f006c012801529d90096002801b0002005403d8025009e03a40dc809b02dd013e012807b0002001405580b50162081445f851d1022312c06788d6804b01ec0008005015602c4102804f008e03a401288e300820682023c001008e0012027c001000a006c1028015013214cc29b852d02be054c0f98683009e03bc4a187b5138606d40f38b0d00da0bac701404f8002046c002c00100fe006c00a804f000e196c0388085000a025c2c8965c812f000410281eb019a01de2e8816c800b000400a801b009e001c03f865b00ee189c102815b029e597c19c898313f6048448291f50ca630f43e3825107f20012042c001002a006c027800700fe196c5b8407f802a006c027800700020814ad980fb10b213dc066804129da1472027c01b0002081400a807b2b6603ec42c84f7009e01042c4802325c22482027c00100f6216410280fb019a286cad980150a6e16241a9851c8083000406680cf0ba24bb2015c1f3267d0096000814b1181006e00d80f5003601dc0388001040a00940a48125010a09a40d180f10b21009600d807700e2000410285430722006c1028001004a01ec01583e327ea4d7c2db85bb0b02196c0788957121e262453e402b803601c4102800100ee150c012802b00821d4446e4041818a099c4dd828a8057006c0788071040a000403b8543004a01ec00a802b137605b409d871d0516224c13380c5041a3222015c01b00ee01c4000815112ae06ac32d875f0cb2239a012c01b040a00040a7807b01e2) (q (ReplayFast.packedGroup 6 0xfd66a983f4880b354c20247059aa62572380cd5312650c366a9830c812b354c04a408f9aa6023a1a3cd53068d08966a98224843b354c10e42279aa6089a0d0cd5303410c1e6a98306869f354c1a742659aa60992036cd5300d91bfe6a987c08083354c02041ab9aa606aa378cd531c311bbe6a989088c1f354c30746e39aa6268a370cd53107d1b766a989d68da7354c6f346cf9aa62402364cd531c351afe6a989f48d7b354c4f946ad9aa6366a351cd5316ad1a866a98abc875f354c1d7469f9aa6362a0d2cd5303491a766a98caa8d37354c688446d9aa611b234ccd5313a11a366a98a5e8d17354c628467d9aa61bba1f1cd5307c511466a984508cf7354c4a9444f9aa6113a33bcd531b0d088e6a982228cdb354c50543b19aa60ec21cfcd53073d19a66a9885c8ccf354c4e1465b9aa632f232bcd531959194e6a98c4c8c83354c68a463f9aa62dd2166cd53059918f66a9898e897b354c25e42f59aa60bd231dcd53186918e66a986fe8c63354c683462f9aa63222316cd530e9518ae6a98a048c47354c4ab461f9aa62872309cd53136518466a989da8c17354c4cf45f79aa626322e5cd5313f917266a988d48b8f354c4b045c39aa623da2aacd530aa902966a980a4809b354c02640039aa6000a2ddcd530bed16e66a988728b5f354c43145ab9aa6171a2d4cd53109d168e6a987de8b33354c3e845979aa61e822c9cd530f0116466a9877c8b1b354c3bc45899aa61dca2c0cd530e4115de6a986e28ad3354c34645619aa61a2a2adcd530c5915666a9860a8aaf354c2d545539aa6165a2a8cd530b21115e6a984568867354c21942519aa609420facd5303e9075e6a981d6833b354c0ce417b9aa605ea090cd530241153e13c88908a9b354c4e245159aa62762251cc9514ae128c64544619ce208da00dcd5300350f0e02b8d8e85b30b648b943a389da14521d0d2471aa654e434542d7813a066a00ec00105ae007464842d7800200746a980011a4a0b5c19cc00100421ae435a83a904610b5e39d83a0854b0ce436883c319221ae483186970002008415288ef1906349429792dd07460b5c426828a8787354c0008021054a23bc64186d10bea15341e184608a9b0b5c4268142888f00ec8b942d79aa60a94368800100421d3c4c788ef2b5a0ce412a42a59aa6320c83183390da20a94103884d27560b5c16a88970b5e0a1422342a599060a94116828a854b153483181431906153c74e87950002008415286bd053225aa2a7cd530da20ce40a1879520c627741528001004252a438c87df0c25153683182d70da20ce400082950d0a207a204cd530811152eae880151ced07e60fb81f9000229422a1cd5303fa251a2a0c4a5177d08a66a982288a4b00f4b4f451d83fa150a151cd53054514562758f668a275a8c27f45019aa61402287c001082204fa197c00112fd0c4e5cf8b7f18120dec55042c59aa60cba15cc2b9058a3d4a102c313040a046a27dc5690f5d06fe0df8a7688df11bc27d450d8bae33da285c5e1129a0a642e344d7851248a46e9422b845608ca225c8cd0931080610081c084db112c13684ef09ae44fa283c9b7137227ac276914489d32dcc27484e321dd14064ae91b682c3059c0b0919a8313354c06e877c80d30624a5b404b809601a227fc001027d13f66d8885324650bee17d87f689f72caca5a44f991be00541ce44f7800202fa273cd5311ad10f621e899886e7176c1b9423d9aa608f2042c77b0109131e103869a82cb354c0b2435b8eea0d6a180c7770601086e09b821a80b3016453644c38c6e4a6a06ac66501a9088e2ee822287470e8c40243a5874a311225ec157141911862ed8460895b1dec4b4449f840237f2094c631025108de10c823689370864289446d8aa2282a231c2b70f7511463a2876c889f1794538435b8d3e0d6a211cca708d910066a98a6687c71e3c4b1439f8bba249a1b6c5e119b50cde0008a2e865f023c12d430381d207f468e42fd808645ba106c49b16fd082e4df811b161628ba101c4551796113a0f8c68516ad06a60009342833737440cd8f6709ae3d1a0cdc4d509de3b4a0cbd4c9032e3d9c26b9048832f13542778f5e81df193c370845701dd05de3c0921282e7598cb194145832e331478481931efd048e13a82aa81971e44292899c8133176c04c80cb0d0a23f464091db15c6356c9f5952b0b9218cc3c689e31aa605ec3c086cf011a051400092571a4e0a54147886113760a0425081dd24921d4ca7d80f3872e40fa065c6851759026634280739aa62f32033c09911fa00040398bad00ce02b443b884d06760cd40ad8b91181e0ac455f406781322eb459d800101e6019c06592b502e5032e000809900ce2eb459d8c8d2b75019e04c8ba7000201cc079828f04e206a40338dbd181d0266039839f191e228c90a82850cfe02641aa87a0813302640398c8f242a481400081671676048c065817392fe21e2065c09900e6323c90a920502ce2cec33f8123073e228c3a6820f0f3a080c6198c8b02be35d430880ca8133323c000842280cf01cc033837d06e22b043f78c6080e7000452a874f071e0e0c1c68ac1017e25fc630817703ee303c5d3836902e61fc477987d30766066c1648ee080cf0e7c640806701e6082c1b6828301ea2f3459d960300e6026411a88b316ea0cbc17e88d1181d) (ReplayFast.packedGroup 6 0x644312845108720ad417140b78bb20f62057c3ad23cd018e39c87430c1605ec2d785e12a561d3c0748339256a00040fe86b9046209e433580630752074413a827b08fe02dc05786950d2e139c10d8371039a04fc9ed88ed09733064820437180020852031c7390e86182c0bd85af046219ac13c874f000207f442b874d0d721784a9585a301d20ce495a81c922c6456491a93ad27ce0c64346870f097201d4031840d0d92113445b8cf518aa34ec07b85190cea132c63683711bbd1b264aa8e228d1b07f40e3817f0ec1182e346860b0d730004613468d8d22178419c86c08c171a443bb874f01d2178432183e3144e068657d874f01d20684321864d002a178439c874d06724ad40c8858b0d1a185435c82dd0c151ae60748fdf10ae1d940ee8b928c1700541018ba112ee182a346c58b256a14e409684250e2e0722305c6151b190ce635c87390e9e03a419c8643104616ba19cc0010671162ea0b947703910ce639c83390c16358a14cc01500420a62285d17500225182283c5d311d50ea613380c5075112ae0a58149029a02321fec7390e860684351432582961aba067c1fd011e033a18fc39105d90c660958542850f0a1c18f82a5064a2bcc18c8aee878f1cb4346431f95da2df4143831f054a2de219ec4ab1ced09664f589b70a0e0e8c7d5416992ca194a01bc67f0ea61cfc3248635002a008431e894f1046096401b850b27361274b3f82cf03ca27fc2c5919c806f005401086350c921cfc3a986bf0c7a0cf496983fd04b2253c3a7866f0d0a142c9cd849d01e20f1c14582cf03ca07740f589ff017e0e348ce8561249e2bec0b485e7107a02d458d94ff127234d43e6803712bd02d641e80b48b17008429c80268a17192400a80210c6a1cfc4a7875308a6309400f866c895f0f8414643fd84b21924342861484b3192400a80210c6a18f4411873f129e1afc3a78753187e16ec3648dad184a1244342850b1b62096422a891b07da03c4167800f2cd2228c1c684af29ce5a7c20a870106ce0f2c1fe87d68a171d4c39f8649002a008431a863d1046253c35f86c90aba30949e481d50b7630fc16784af00ae507c03c818a895f0054010808d051a10341f0800d044d0cf6411894f086636b4262858b0aba080a180c14b02ae139a115c015004208ac18086b50c860cce39c850a860308ac3ca86fb0b461c2c38685e1002a008435a829905e908aea0b864d060219fc3428795002a008405f88f5066604fc19e8653045609dc36585b30b7e17fc39f8b93256a39dc0d884ae8d971a14199801511ea0cf44e6822a867b1a0433f833d05161dbc00a9463017e1cfc2cb84392cc623e4140803f12cd0cf6342833d06651a062d786cb0d9a2bea19ec3b310990cce00a88f50cfe1e5419943018cfe1a143ca80150c9a23d4180833392ca1c74329871705190c0600a864d28c619fc3ca843306660acc1808438866719fc3ca8433067a0ccc14582b508721b344e641ab83562342331c40d2619182610393d283eb1ce40fa45d18e1207c63a1873903e113b62f087430c8e16ec09944e998ae2ef20dcc1b904790d6e3428184812b1764a5b9219105616b48bd409181220252188c76f06b60c4217dc2fb11490e2603c80750ba224fa10ecf571b8e38120e1c4e91ead065e61981972852065c95a81fd0386087429b883d081a0e246ba81c1254a236c0bf8663199e1d3427686090d662e2432bc5b112a91826000802107a6128427c86090c92190c39e89af0b5d18261a182850e7a16bc1aa80fe89db07f495281c11aea000491e82eb11d228e437185b7106600341ab83ec87131d4c0cb421d832e58b40cb92230ea6260a0e1c1fd27d250442ef89ed09da488c22492ed130604ec3a8838f07220e24369816f000200840e187db0529070e3a0825127c5065e61996a303fa50bc02181c3039227b40f2821d0e9e065a05ac0b506ed14760fe8001089201d403c867b0a390f2e161875929fe29e4b0b40d7930605fc1e540779ece1344824405183fa000401081eb00a2035c03b44eda8d24bb42c0425ba692007c12d811289ab059c90243d5874e2a541bd8ab08717272c2e3436f82f61cac32b42a380561a04015878f05450406080826d1f4a3d9a182c9f1087d04061368dbf1ece13547d140b58002059c1af80b5082a0c1405a828f0516059c1af81010e320574299853f0e9e3d9482a84f1197d0d7e3908ffe82031c6405a81670e2e1c5401a85d707aa20ac43f88290f4610541e784ed05160a3c337853f06be0e2c2f486090e9e04021afc1670e2e1c5438c8fb906de0d7c24289711ad2188a276c0b5082a0c169cd871902ce145c0ae85370a6614b40f78cbf09420a142bd83051eaa13c466c8a60816b059c38b8715079e1c648d6815d0e4a3d542768733016a23fc6474733a736374c1af44ed80ce0a2a05ac15d02ce1c5c38a871928ba507c39985bd016a079c22a84ed032a358456647258e321c92399d45d283e16f405a8d590922188a392c067190a57aa38cc16708b220f41bb87170e2a1c6423487208e2b1c54770437786ee4092390cce71f851c667ff84691dc11c5e8db80870112188a38acef1047e3b6a389ca251596129456a47118992046442f856e8197354c06541f19aa607c20bbcd5302ed03be6a980ee8a17354c28547079aa6256a1abcd5306ad))))) (q (q (q (ReplayFast.packedGroup 6 0x17f42de86ef06a60a0c2cb88a30bea17fc1ab93db085214dc5044357a47a17e42fe83530f260eb439685bd0dde16fc231859711462c6c13885bf0bfa16f437785f906a61e4c1d6872d08c632041418597114617d42ff8e0107720d5c212847f186d0d5e1178277045a17e42fe859711464f6c3c983ad0e5a0d4c2de86ef077a0d5c0d8833b182d08e61478793047216d431a86470b4625b400688f507c2165211cc27904e20ee4a6e805902421e4c1d980230472193c061813302f614542e484330732005c00c927d031f15e42c2818e84730ee4a6e80590242194461185e3047225b447a85959072019a11cc2790f260ecc2cb83350472005c47a871100cd15fe03a8079123d15f6343867f0d0a4ecc300825c8ae740f40728ea68a4f0004a3b813e813f027c050811a8a3719fc30244578ea60d6643b81a883bf001422b875306b211ec0ef88770a365004215451b8ea61d343a3845706b2191c074864f1302001408181de89bb2b6c226837b0a4d077e00083590ea6161423a857f000a21dc0ef85b321150d6600284570e9a0d6438e84dd0a3600044bf9355138229746598c93094e3c0a28dc74d08ae0d6438e80050ea6136226ec0050a5d0d6600083591376001414a435986b213dc77044d9800209ca1acc00508ae1d4c3a3874d09b25a0426e874d0e8e115c26c9681000226ec95a80050ea61d341398c8d05224fe465083591515136600287530e9a136436f851b256a000429b8231191a4fe41ac860a8a371364000853712fd136600287530e9a136426ec00104e625fa26cc7530e9a1364081c0011411001600292b50ae6190c324875301d21cf42d789af0cfe1d3432680150e8e15f426e40058ae601c432186490ea603a439e85af144e26bc3a6845704da19343a3800502060bb417294291b5a361421241038cfe00540818a1109bb29a45278c2101422e22081c67f002a1374a1491e1250205740a681590b0e1094318851b0206356409044dd9eaa0b1c1868193212a423426e8204861b0384510811a800b15cc03886430c921d4c074873d0b5e289c4d7867f08ae09b432680150e8e1584002830d15f6109421085fd016a082a2b9c0150ae64d5477045738ae63b822bec74d025a0c7a2b9c6430c921d4c074873d0b5e289c3a3867f0afa19f495a874d002a505c0dd82c710960c7c61440718c8619243a980e90e7a16bc513845704da01c416e900080e3190c324875301d21cf42d78a270cfe1d3422b826d0c9a00543a393f90ae613649aa897f00e1136695a853880e33c3477e8eff1e0a136429c92b5242a01c45d545738ac219f49f285730a71115e34287470e7a115c92087470e7a115c2ed875301d21d343128a651246165431b808d24ae000414a828f1ae64922312c5370e8e1cf422b86852bed182e7aa90b32132562494f45b39bb24f6a12ac6d10c7e09522cdc317136915dea8282e9183515562cd84210bfe1812297c9bb0285147e9cd8230899702b43e544bb88f2476a21dd3e9087506be0d181af024112de1449585092d122e1568b1705610d460bd83510aed06ae15b81ab058d11461e98977096511062068c3287f750242d9941e87ab0f5433943d98e721d0c2ad84ec87970adc46c438b8e9a1d4c13943899a2e289c3984385876208e21c0c52f248d04f6208813c849700043e2868525d6484c12582791a8e1652057c7490e7e1844057830904f218f21a9c7390e8605ea199c687006d0cae4458487108620da191c15f11a10c662ff80610aa90bce8d7840b0bf60fea122c5d5248907663058398838f19843c786d90c0904f6206808c81c3071c0708acf048a076412286df15062e3c56a813d01c22b3c36286f3114220941798ab915a64d4456042f3827a0bcc18c41d98a322b3209ec1d9157204f412241d983b20912070cac115a65adc070431980022892136c8350c8619242df833317d9091656b95e115a507ee4118596827b2a0c194923d1545038655c80e115ae07ec09e40e181c22ae20fdd2e315a503865698529177603840ecc32b150503860ec930900ca000451280e103f62b2a0ecc1d903f7041c56041d98002289456a831705e620844448acb0e2619c4541413d95aa0fe41f38001144a04f40ec8acb08822b020ecc78b091903860fd80c901c2122c8ff87230eb61efc56b884726460fe2070c48501c21c4c0e3cad325c62b020dec1d90a3d069e65f8cc3199105d601d80f51cba20ec0438550826f08fc7e640778c9e191c1c54047a47a081c03b816d03d609fc83392570b7e199c2fc85fd0f8a0a14032821f131234940c88137084e011c68d83ca826f34940c887591836069c5fe92490c5a09b45fd8c2b162a0c8c122407782ea04dc02a815d02b6052400080210f0601da0bac055007601f40ae815b0292081c0008021026e04b418c8783071221241c280870702071a09bc15b0292015409b817504de08ca0bac055007605740ad8207000200840ba82770c5d05d601d801f247a04c209bd23d088d01de0de8352808f145c13f93dd24ae16fc13b87c5040e419c03b833b0766011c0ba4077840e199c28b827f02da04dc10b8427131201dc1e5427f840e04ec25b423b8b7e1a4c13f823a87531a2c29c43718d1204ca10dd2d30a710746104890e839b49dc20f8167002a1c242ee815d09765134056865d0be2) (q (ReplayFast.packedGroup 6 0x25dc2288253073a580c02e80ff0c6e15f42d88285144e21542bd837b032e038206ac04f017a0054619866f13c219fc34285e305e608dc1ab80d5107a505c220897704c60ecc0f792e308a20e741ac887884c725dc00a86851d264b8c1e940d5817a178c34280d504c6023206acc3306ae02f433789e1009e08dc00a85e30e7e16bc343867f0d0a0354131c525030907be2e7834281ab0bcc167918d07661cfc21485bb01aa0d0c36a89af13d2266c3b140d594220da40f783b30af61e2418b83ab103a1fb41ce80d5048e098c1acc3911819035616d83b301a90d5e05e873f0d0108de39f80938d0e19fc2f18643287a1452027c0bd0cde278433f85e3009e190c049873f07660b3c3a986bf13be0d0c16d8391140e03847ae8eeb032a40fa049c0bd0c861a1c2f18357012608dc1ac40938126178c1ad80bc86b302f433f85e30d0e19bc4f0864306ae27c44a785af0d0a024c17a80152ad20f8c33b8dad2b761d540d88b11285218ea1abc0bd0cde27842f186850126284400a876f01860d6445c956906ad0d6604980bd0c8630cc34386850bc6118430a4093817a190c33789e10d0a178ca0b844128ee024c3b780c30e5a1cf445c88a706ab0d2c0e489550235024ea0b883d017a013c34285af06b20a141aa80d909864c9c049859086b3013c05e867f0bee178c343866f13c2190c4f89477107a30cc34283430c7614cc57d83ad06af56ec5a8433391ea14044b695ba861719bc4f086bf16a238041af82ef27b9013e05e8c330cde2784343867f0d0a178ca3b8833280e003c008803d011a38042208af71696190c136804f12aa195c9d9932717520e2442a85cf050a2d343368b4f164642aa027c73f0ea61d3c4a7866d009d078e0e48bfe81b32554add8af681ab4bb41f640bd8002178c144865112620a3c14a918d014a035405e80d915ee2d244aa83b3097e2d4206cc29505120a3c8c680a501b20ecc25f84a12b8e4fa41af40d98bc60a3c14a8289231a02946ca81dd0ca2035405e89312492154c06c805d2b76290c2a08bb681b3178c3288295051e0a248c680a51b2a077492480d90aa6059c1e485250c29076e15e8ede83672ccc80e412f8e0204ba0c3c78d118605ea00dc479066611cc23c842d23b6006c212842d08f218d4328801b06e623f46e78ceb0ea61244247863d000202fc0d9858f0cb60e3c2828e12803711cc6e7874f1ce61d4c00d8259030e328200dc4790e7e23f46408ceb1ce61d4c185835709260d640f181db003615721accceb092611e432d84f686af141c2e9838f017d0c2e6758479255a140c247865b0c7a555c3ea42f38c6a0ccc32842d38002315212ac17b244e0e7c38d425394de32fa125cc8d12ee39da11cc6610cbe543a10ed20502c21a1c0a1420582b607220e6c4970896042c5cd40ab80024f6a037c06f01560d64a3b41c390ee4d0a08bc4cf096902ae01e917d27d258ac20d841100de00f40da85e501d2070c08b82891a4e126434a86970155045e01e93e92c5601bc20d81b50386403c8ba93bf282e045a0dac2ed0369070e3269174822f0724000892915b501be037884d2c56050c03a884d0822106c9f487950516198408b896d0ca61ce42e041178cc212244e6406fac56106c508811700de00f40ad82eb22ea1934059806e829f12946764117ac56106c80993e92c56104401e806f066201d408b8db305a60b4420d821d201640646748cdf0dca13d4872411781d2243408b85b9005101be0e6815b1eae58ac0a7841108364fa401e81c30bca45d437a806f293608143de8c5b0b3e402c7f1901109a212d427a86070c9a3382102c1c30bca58ac208841b029e01bc01e91750002109c86d864d0a3e31520e1d62b02b6104420d800127d200f41028dc90386178c3268832838708e44688c2922fa070a11cc3dd043a35e445b4205983623441ee821d19d10736b15841b142106d64bc871d06b9047e093810b17dd00260e68c00800f1ff43ff82f1047e047c0048006831f3d5c7fb82bb1fc5002e016800a82ef0f5454a40958dce0252052c00104321e4c147827902ee015405286470c9e145412980c2814b05dc02a828f049609dc13c87931902495c19a89bb04aa02fc43b874f071a1d4c39f863d076a02bc18586db024225c4052935f00fa1324969803b172203845d384a11bd2223c79f40a580aa08642d084a100f2269c052818f02ba37b40da8c1b0b3642ba0c7c0bf0aee013c102897a82ef1e4c179818f0b6a191c2d1817712da50f411c41778f260bcc0c785a30c8e18cc1478279011a05dc4d288770e9e0e341ab9477097e12846f483b19c022c6a179c253051d063e0c78ae30ca217842f1823906ae018461f861905e60954057827286af10944dd80bf097e1284134c97f1dd508e61478271076604fc11c95f115ea255405f8265a56a2d0a0c7c28f04f209c410c87930c9e013423085c70266030c31084330a2a005c00c826507660ee43aa927d031e170a132c793051e09e42b0804d2a1202344dd845711621d541da83b1289e0a2421283a8809b156c02642538bf217f42cb88a30f260eb4396825306a616f437785f50bfe16fc116827104ee0a0c6408357077a118c91e811304ca46b41348dcb0ec109961328be712c9099660d8a091bda4e0413286c8877b48f40898c5522ae056c46843578bf2) (ReplayFast.packedGroup 6 0x7942e580d10c9a05920e9c21510ee04ac07582310cfe0eec0af884d095604b409292b5000200840eb8301034a05fc0c18d3b0b3257e40ec81d281d72134096812502564ad414284350c4e0c044d680ea842b0a2c0b5812b2c7a12ac0968125256a07f40008021086a1abc09084e7034a005c0c1821512aa0c649cd87610a9505ae092812b025a0004010828b052a0c94177816b045e2732185c483099210ac64743098baa34ba0d4c9bb03510bbe33088f885bb422c758908920e2424c1959086831b16dc0c64007857a001a026c7430099014602882a881a718dc06941418002050205ec5cd0179002620f8008858310441fd4239802a08e2137c001004108a612f8974819714c406541ff8ac60ffa04dc03d0135029e0f280a6839f285c34d41698ede12b20a8c4f1058105060ee83468253145c16e406d8c9e01b2083c13b04dd03d615b8df8818b18dc09440bd8b6e073a05ac0f50451016e3e18df6800b057402d8309020e02f420d8167016a031429b85330a5a2d6c0a08005137905064e988f1098a0ba444940c5816a016c18480bd020e19fc02a8687051609dc00080210836058c0a8853300f214b4311854d0a86062c5ad86450cb102d618480bd020e016c343867f05160004010841f0836059c0b1815100f201d429680c5016a0d7c13b86230a8615fc0bb82ef201d03164e9854d04ee04dc18884f106ed02d602d8533082a0c24083828b115600049a1825280b7041c02d807180021fe202dc05b020e059c0388309002a4d0c05a40718612058c03886870b422d0a038c309020e0a2c13380c502ce1cf40a081690612041c0b3815d0e7a0a2c13380c50a6a071c038951d112505a6136853882830c242d7867f020e0a2c13380c50dae0b3202dc309020e0a2c02d868704ce03140a0822d0a35050602a873d0c21016e1848015020e0a2c13b86230cfe059c02a8687017a05a48d693b302c602b42d0830b0a7205048c6939b130e0fac31a8d510806192c02d41418c3205041d481ff0c210c2e2d086ad0a710c260a1810782ce041a164c43f06120d4215dc2bd05923d4a083c0bd00020aec20a841f0a660c2c147939b020e0d5c09b88bb20850d5e15d841500020c2c147939b0149041e15d841500020c2c147939b0a5a14cc29b841f083621dc1db816302ba02f41ab810706b233d4052835e86b30d6445b84f1014a0dda1acc75d12720d7c514854f04ee2ad42a6903a820f041c45d8a2909e22d6a1abcf5506ae041c45d86e71f3d0d5e052831086170aec43b82850cfe19341854137a00e04dc82a43119eaa3d9411f8f4e861701e4299841f08361054000802102a2058c33d86bf0ea60d5c9ee84c9092e02d41e9830a85770aec3428001004209b415d867f10ee0edc0008021097e14e432486430e7e253a15dc4bf10ee05440b1815d000202f491e83b707060a3c60b893901564e6c06e866b03aa3544188817a85333d9c7fa82bb058502f60b3874f017a08960008dfe817b089432680bc844b000402a87390e8618441d6874f01d217840b3887711f606362e2869717e102f63a7800102ce02f46ff867f0b9102f605e874f01d2063439c87430e9a17846ff86430532253c10d40bd8e9e03a40c683fd0e72018c3a1874d0bc220f420a8001027e02fc05a820b1dc6089435b80bd02324fac69384c915ee2d244aa40bd81d2190c14c8699247a02f43b284c91315089607485e126921b041128d5d0efe1a5c3309254831b1d3c074870d0e121be4136863e812319240488dd306b218d4324809108aa1cac6e985b1031a0e4a048c00f012212ba1accd9106af1924179832390ee0a2a0c6c18d0c460374a8b82f306c90b5e230884483b73b840ed8ef28507302c526420f841e0c3204fc09f1492028c516420f813e028c51f4145968e041e5b682d72d0a2db416b950916aa0514583828516de0a0c51e84a7256a02fc5818a8901462d7c107879f16d20d5c5ac8851020e0c8c79d4357894e195406484fb0eae37820a2c14516da46cc9718b6e85af0b5c0a1432389622d9216bcb6d25c62d1a12ec57f2441068613a825d0e5205ea0a2c00114790356027813e817b1e3c14588ab082a118414640939af21282027c0bd0cde2784619804f0cfe1a142f186430a6e0bd2027c0bd002a1a142f1804f04c6061404980bd002a30cc027826301aa19bc4f086870cfe1a142f1883d282e51dc74986430b9e1a6416b855b0e9a068407081450a7e2c8a16bc2c705da2c42049c04f282e51dc2f188330022035405e80150cde2784343867f01261cf4396872b0e4e1ce42c583cb0dfe0bb40708a4d183e0b5c5c04263888255a4046404f817a19bc4f086870bc6013c13185ff18f630fc06186dc84c730cc0278441142202f400a95690cde2784343867f0d0a178c32183e30d32098c0d384db146a2d542b9836a84c730cc05e801507e1013e05e86850bc6013c0c241eb8cfe1a144b985ae809f035402780bd002a30cc33f85e3282e20cc006800f03d625b49d985af0b2e162c395831b12ee4b8c1cb80f7073907ae05e8c3325c6178c4198011001e51dca0b883d01aa02f433789e10d0e19fc3428263175218d422a846d173a135c2e792f1051607940f58589233a4e743a683231521098e2f1804f106600440079417107a035405e80150cde2784343867f0d0a))) (q (ReplayFast.packedGroup 6 0x326c05692ec810f0d04019833b050a0ecc19a8207010e4ffc34b93490e5a1b3a043c08707661a1455f408780a60cec58783410676306c02280330d4a014c14283b3066a0c5c0008a4b17ee2f6c36380c70442021c376889b0fe6201c13582f7048e092414b927d1805021e19a833b00a62fdc1428bdb04420d0460d86c70002292c01983170eb60bec09a80b31829011601980450f3a081c2b6404580a62ec2019c04502a6014c019833b07660cd41038c170f3a234411782850cfe031421982c502250116019833b00a60ecc3ce8207010e4bb40224087840e0cec1d98053007200cc3ce80010aae0794022c67f0356305a01fc05307660cec19a8001080e02b49af8044806700e400092b5006602e44b780870b224812019c4d500661a1419d803900a60a141d9879d066a0d04103803f17763514451815322fa024c5878c1300ba274c11a8549075900fe3428207050a1e744688c67007e03fc00f867f087d00fe10382850f3a234463395e700020df40538f571dc6047451b4033a56a0cec029828507661e7419a8207062e046c01f8b7f11a20a5c1178c6700661a14053833715de049457f81f702f20be457e85290c11029eb018879138e064c1b082411d1500fe3ce816080730cd419d83b300a60044142800d046600fc0ad8039007a01140b3821d17610116142879d008a0a1450a864d0e9a019c21180f6808b19fc50a843f119623446dd403f807e0a1419a800d0466003c02983b3008a057c1428685264e2eec0688bb0808b00fc02980450c9a30ca01fc3350022014c1d9879d067600fc05386090a5219fc21f8d2d016719fc19d8341000200840c882cc814f014c3ce83410002029c95a80bf240a120410d40a7807e0a1419a800d0466004402983b306760d0410385392bf2488c9768139126a1ef4587868509b5014e00083f10c9a149c02984fe812716340f082c480a71934971828507660cec19a82070002014c06d82010392279c6ba92a5081a060c0bf8563014e48a40cb82530cae23b40d640538d0a193402992e3050a0ecc3ce833b066a0d0410380010042178c33f802b001a0044119843f012610340f583f511a22c6c0d1887881274b8c9e9842907c623441a68b1a80a71934289402ba85e13fa004c009000a2842004c009281600045d684ff1acd00661c5840480130024a058001175a13fc14a91db16a621da004c001012632fc00c85dd050e002413e80010042014c01586830a42069a015c02b0d760062015c05300320a1c13e940b00560fe419c86b501c2308408e901d1eba1334927903a80a70a1c004903c8033006403a8c8e8033000453080530002008400c828704fa049c097844b002e0384032860303ee331c65c8b510cf259846648c79071a2132029c0190166000414a828700120bfc00c82ed05d20edc1da866904fe0bb41bf82e9042e16242db80fa80330064143800904fa502c0ad8c212a0a02ec07c8cbe80330a1c00c8053003e037c49c8c2081bf005c3e54053984220544a28938803301d402a80530032039c31380df056220546074009a816000420f800902ce05740b180e70c4e02b48d6855700fa24e41c086fd00aa205c51189d3183d0a1e03c8bac8127323420b80928503192432188230c7908be11785a8834b069454392b516d506960d28b63050e05143628b5d0a32000451d81f70d722c743538b6b05022cdc1bc832705350a1eaf08b6a834b06945b540e3802e038a140d2050a662d1211cc5b50b8a18d4693422f855a08e436942238e0a4e2a10ac0170891053e0008675029e3352035c2150a6e023403c82a500424fa43e2861b0c3a36441118a6511f20a046bd8be9109a007c6a3817500d6191c6e9875303b1088e30b8021113a199411142158a6e351c010871f0e3a252c3a78537011a21343219400841f005c00084ca820f041c9ee41e388620aba0ecc4830131074e2f9928283a314b4262418d831a1f3a0e2c10b002e04c20d2c5291421068e186820f050504b6096842082d705ac16141a188b202fc264416b85760a620b2c289231a08c2096c0050849022e007801f026204b40458e08825b505c0f1401b825a4ad400d8b5a827f005c9a3401b825a4ad42b1856516ce3f7c0c1801703fa358400d81c4825b04b42b58b5b025a15ac59f856324d504b699d8a848257488415481d0824b031c1428aea82431eb42c940eb802e00040e49261078a23d46c7844881b707f44f3851d07bd033e0d08280814f0fbc369407f9bda051200bc4ab024a04ac0fe807f002e068c090843501e101fe2558125025618dc0674017895604b4092812b256a07f4000802101b6005c0af80eb109a0cd424583bb00c6215c03f8231086a0c940eb81a503b2097c3aa85a311f2485c03080a50186193c053407f804219fc32686430c921664a3b8511027e57e403f40eb82d6005e06d84ab024a04ac09681fd0002008407581652c7a21dc143828b052a10d435782ef0242069400b831903061fec9cd8761174d03ae2558125025604b40fe84e7086a0c8a06dc0db01d605962558125025607f4000802110ee0a2c14a84350d5e1a14177801700ea0c64212934328ed036e0758125025600040b5813f07e250a4b49858b0606036c326806304be029447c823081d712ac95a81fd0002085443b815b066a03ac118868503a6) (q (ReplayFast.packedGroup 6 0x123457c404588f618dc13a929b039e0f6405986e111da022a01cc001001a014c14a83b300ba0084214807502b636dc1a5811b12aa18dc2dc929b0b6215fc383402ba01e25540ff400d8c9a19fc01c828b00be13fc343800d0056005c0fe80450b2e13fc2f180010042190c031873d135e0fc4049863b1471011600b9417039100ae006805f00a600e414584ff0d0e00ac07986430cfe178c00080210e5616bc4a7875507c61a44285819f27364a44229402b8002017c00686430cfe00e414584ff0bc61a1c01085970e7a029c3a692ab135e289c04982eb0c7636b49cd88330b0e0a9c6ed400d80ba017c029807301461cfc2d780010ea60114add896d001a00aa051c4ff0bc61cfc01c828b000200843218391012501ce02f84ff0bc60174002850f0c9a061202fc64d0006000402989031762323c4438a5a80bb1a1402f805d0aa6000401086412a6d017e029805d00be1a8403985530bb60004010862703e613fc20c840f0a4211ec14a88b10676118c213903c80bf1d2439f82510d4501763508073000256b427f847b052a0ecc12f4053800202e427f80530d0a01cc23d86a100ba33e412f405d800202e4029868509fe103c35081650bc6106420e855300e611fc23d803f15b622dc226828900421904310927303e617c431e8521033e4724080805d253612f202ec0f71a76159c8a84053800202e402e828f00a60a2a019c0330515017600080b909fe178c05d8661018e034406a805f081a505c9cd883309f20f4c006800f1ba6017405180db01a625b42cb80f7019e117477440a381aa13fc01082370145017600080d100ba02e427f805f081a02ec330802101ba1cfc11b85f7072207ba06ec0b909fe017c206939b01a2178c419800f1ba600340638001282e035405d866101b6162c4b6859680bf034405d80c70172000421480df00be0fc406e405f8d0e198427f85e305e61cfc8c6817b00be085206fc0b90002034406a80c7017613fc2f18021017e03741798237231a13e41e980a390f2028c0508a2a81bb031c05c84290002034406a80bb0d0e198427f85e30042190c1d284610d32036c5ce92331b6213f421c887b1b59036e8c683d310f2117c67140d18c9a02ea067c45f08d640d2063c0b90a1e001405d84ff0bc6193430a40bb8286017600080b909fe0ecc1428289231a128445d844d08fe02ec06380a500b9031e00080b909fe0a14144918d116e0ecc250847f089a11ec45d80bb01ee059c69d84e109c601bc063820515b5031e1be819918aa3bcc16f8ecc817713fc1428289231a128423d847f07660eec2f180210c6e034c13a849f0d322b6c05d81670a1e0bd4114836d0e720cec30740bb817621e40cc96028183159ca5640b98172193406040b980024f6c9618001018211c405c40c1800232342a5865f0182539c00140c1800232342a5865f0f1e19243218c3300420034060872b044e4e6c01c828a81830044007800d194232343c7854b0cbe00842b785990496187c1f1873d09a502ee0699532817313fc01093db051e0a548c680dd273619ac1dd83b308ea18d422180b38c9e0f6423083991162033a053c6490c8607ea043cc8b010b32fc042935118ed021600083a7197e4b8c14a403f802e2a3a001c00300720004010878f0c9a192432180bf0d0a021c19f803f006e1cfc3a992d3010a0cf433f894f0ab20114add83ad0a2a2bec00683e107520c2a022c0bf04162d4400d8f3c807f1e3c0438331007e00e4145867f0c762bec022939b03aa1cb42dd40458f1e19343428087007e000401c80030cfe18ec57d80bf008a034c1d6873d25a60cf44aa8bb0808b000405f8044810f190c324864d0f1e00e40008021051619fc0498087014e1cac16b939a814f190c324878f000600e400080210516024c39e872d25a6009419e900e8127071c4ef8342810f0a0435f8342808b25fc0224085a31a0a2a001c0030c9a021c01f92b503fa00e40008063051619fc342939b0a96021443483910b2e07041998b42810b1a1433f80390516190c3248001004202142e781eb10460d0a042c277010a243c2c88d2b0685021e3268003256a00fc000817d0302060c48d824b0f1e018c33f8087262a28c2043c39106620bac31d82b4800700fc01c828b0d0e19fc324864308c2051c0018189010d000e0fe80030c56184c39e813e810f07f4976821509520f9424e8a030c72165c39f9260807f057c34281570002005c0a58401007200843c7864d0c92190c4bf828b0cfe0e9401f890b056e0cc416f82d105b6075c02282570936261c34f8129184634ec126404590f25834771403f85160c4c1a189f71dc500e619a833b050a00cc00b803f0d0a00cc0ad815f00722eec19a879d0cfe10f400b82070002052c200833b00a60a141d9804505560342022c04516fd00e6019815f17760cd43ce867f087a1a140a5815b0072014c14283b3040e02cc5d8404598a62bd201fd1e1046500ce029828507660cec19a82070066021c04982ab010e2eec022803300a60ecc0008021007e4bb433f85e10b92018c32683e31726152c05f8954807f0114019800100c61934111803e810f021c02280330072014c14283b30f3a0cd4103816702a6029c30180b38e9a018c155864d063a168406080d0814f00cc14283b306760cd41a087dd0d2e096a049c0010fba) (ReplayFast.packedGroup 6 0x324a047c00514222d42044c66f00063f8474b8243297620ac43f874d0b4a1b9c7fa4083809e020422e8edf08e63fa2040c459002a00842f180031fc21a147f58ff304da11ac7f892ab00ff54743a68f5316723fd203ec00302d60ae43a78fe280cb081ca0040598d4e021a024c03107ad011e08683a08027407400985e300524aaa022c001000637fa014c0010006070a009d01d17a2001e80e8007008e004c0ad815f085217fc16d805929ba00a2009d01d0046001c0238045083610340248013282e410c7ff902920823bac3738308809314dc17085e504320fd4021818d264a1d1400b8159029a04c48f08109047501163a7901d00460114023c003251e1074046404194ca385c20440078046407400380410a2e00cc00180458e3a01fa020c70f05c2179444a80390082000c7ff40418a2e0c5c7e18feb20760bc42f69029001710440464007a03a008c0038fc317a240f40018033083610347ff904320823a8c2f282e10a5622542f5903b1fd61a3c08282f127121f8440082a1068a40a41e0804904260104775800b0102020c7eb9233205d010612791c0800f000c003403d80860712003d01d0086010480e8023000e3fac7ff803320820af43738c1b053e3f0c15e8508800f40740118033056e3ffc8208fc31fd61b9c00382f1065900ce001809a804700cc80e8003004500a60d780448047026c01180431c020d7c2928055000205740aa801700fa05c4051806f007a00a495482d90152457413b82710aa218bc044870112aa01ac4958cc1160900a602a807d002e05540a4815d0002153c10f80650e3a37b408f8db50052023c2b48955178a046c52481f723fe1efc3f98e1116ee09dc2a8825d1532485402340a3813638041af801702aa057405181e500b209dc2e585fd01524eac22340a381363804021835f00aa005c0aa8525004615440ce818b0f9638041af815d00aa05c40aa82e105aa37b42c0903d207640a47f581172085026e9f4928f011900f60598038806700cc80e809b00064fa41af80a3007a09c48be94170e9e0d52051c03d27d20d7c02a807d083624e438e8ded0aee306c05782ec8137407400180c48067407404d803327d2028c167835e814700f49ee8055014601f2063ce0100e2410a04dc09b0067407401980c5ab8e38042ef868500ba10641df409b81364072019c033046102a6083835e8137000c9f4835f013614fc14540a3883609fc145409b807a4f7402a807d0002106c13f8292809717c42f7863c805b1094519402b87ba0402009c013001e11ec23884590bc6000c9478523081a3a647558e9f1d463a847568ea90dce17542f48083090e183443e87a3230a0fa421b84f30a7614f4a348ea48027003c23f8e80801f505ca3b883d005a00ac8be80131bc63a04007804f018e117c04d402b809600aa04dc0a91d85012e016883d009e505c025846b1d01012ea0b85e3106600b4009809a805f2e3423580ba805700b441e9477009e1104a0b85e31d8e3a1c2328ec105e62ea4015402da82220f4a3b804f0882505c00180c5019e00bc025846b20a2414c173802c8097410470090431eba40fc49c86e7014613bc3d3402f8006505c2209477107a504402780c5019e012c009802e819f452c05d8ef11dce3bcc4a482448097505c02780c50bc620cc007941128ee117c06390370026012a063c0010bc6000c237856f05e654748b482c7034503160018ee11ffe11ac0ef9002805f4104821903b1ffe00bc7ae4013818a178c419801300221e3c321867f0dfe19b4395894e818b30cc2f18833002223f42969246809740e4818802f1eb500b6a0b8eef005a110481685d50dce012c072903e8177160c77040b98e3a37b440a8c1a808f011c47c40b3a6521314172407180e2177449781f503e101c603880b3247a0a8a059c0030ba2185c30e87030dee0004147806b04ea0952053cd2717264c0c10140a39d4640a48df8f5c812706dc1b3810d04b1022e5328e17030d01d600b80d680e70e0c001924880bf00041e6405d80060232029c1cb06a501160ab86e08083005c076403f8a32053a01cc01705f9003603180be8007003495a8791000600e40008209007e23f461980bf23361684294815302be1d342ba84c10d7a0a3c8c6897f13a6128c775403f800200341a48003801a00e43cd8161000500e69a5800d8072034c0068001051e0a5419a8987014900e60068001007e001402082950766011401c834104e501160068001007e010414a83b300ba014c19d834102b61acc25c40418bc200fc006805300020a541d9900f008214049f58eeb2c5e018c2744041801a00040298295007e001401c80ad06760cd40ad958111da305a01fc00d00ba014c00095bb007e01042f093eb051e046439c874f1b2a1d3403181e5017e082c2af80d917c63cf2020c053001a0174add803f00be23f40228b1b0002003414a83b307720eec02984630362031439688b1164e18a40dd804112aa2c0202fc001001a0a541d980530d662c6c022c001001a07b201fc03f008a014c006805d2b76000427f83db081a11ec23f829507720ecc1088a8502be0d2a022c039007f01740298bf48073017402984ff08f611fc01c85252b7600340d2852507ce0a240008053051e463414a83b307720eec23f847b00420d0401f8335067604440228955066e)))) (q (q (ReplayFast.packedGroup 6 0x6d200ec003011a015c3c7873f0b761d3c3a98afb002a193413180370c861924010867f08c200741668561017a102c1b38845010a03c40d0401d802a00840b4863c800f106ca0b8001000e1a14001864d009e003c3a6802f07a5002e003800b191a0cf423892c2800f000c21d80071af210342f180071af250b402e4007800e007423d800b002e106c00b88b7000622ec014854f0e9e22bc0f384e1026d005e3b887690eee000c6a482790de1001e00e8647001600842f18003000e0f6402680531af21d3c0318d4900de48f426e4007804a0074015802907b6005c0768007071a5002015c01d0c8e000c01085e3004a11ec144800b0056001c172873f0e9218f40368391070e27c41d7944f027a10a424b81591a9217f41c2402b80060094046801d0c8e000c01085e317da0f6c0e282d51411009600e847b282e0a2400580330062009401580358e9e00a2015c7e5116e0174015844d00060744a27819b00962e3445d402b800606a2012c00b051200c43f288b700660074323847b282e00842f180030822106c17a802500c60c7c015402599ea22dc0108adb037a4aec62c8307020200fc0124031800600c420d82fe804b1d3c03d401d8016000c2508263096d002e2f18003277e12fc3c8800b142254ac47e865119024faca3b800f0e9a18cc06580330b4225ac0ee83ec80174efc6194007804a4d2c00e8039004a00040108043000e178c005800f081a11c40e6864d18a9002e00e85e3255600940018001000e1934005402597a200760198003004a0ba4003801d186600ce001843b000200cc01a802502ca000c174800f277e001c62a83cf00462c6a01ac0330002000c01282e9000e284405c800b98aa002c6bc40338002000c012864d001e098c3428d0c8063000c4884025806a009401882890002001c001918d2bea1d343a78063055600ccb4c83550f560f6c0248d78806b009401880010042001c2f180032bea1d343a780632d3200cc62a83550c6e048c02940338f2e4efc6ae4031800200842f1867f000657d43218052804b1d3c00182e31866001c00ed3bf182d001e001800702d600d43a7818e800f00cc01882b70bc6000c021800725521c3c22c84710002008439c874f00c64efc32381310396007443b8bf1003e04241908363004a16c403782dd0093198c0054007856e00e4a1480310bc60f3c0019157136a0124007852308e211fc000800702ca076c58493bf089a22dc1e6804b81822b6a024c00317a2002c15b803900622f44144800322ae000401083cf000e2844019871d0086178c0e681bf19e900ce019800300e205aa01ac2b91eaa0afc7f04031802a00840018685006a09b401840358006005440a864d000605aca1489b522ae013c6cb846b03b500c6343867f056e113a006c001001a3fcc03880310c6a3fd40248021001a3fcc00184bb0512476c76f8fe508b2115c01a85d91fe202dc275882d110a012c36f80550e921cfc35140559fea000c0068ff3009200c41448fe523b6115c7f884eb08b212ec76f8035016e20b44388fe3033215c2018c0490061012e2ed80030d52169c3449157009604ca024c00d0d0a3fca018c00d1fe63fac001805500620b948ab8c55182e1eac6bc845704be105c20982a90fc900c602a8feb1fd23fd40068ff30bb61d4c7f8845d0062013c00493eb09423f9474b8fcf090a176427581e9009100c63a98ff100aa00347f980311fea000c03b847f1dbe0f3404d80031fc23d4cafa807d032a2a9a03bcfeb1fd21d4c7f8845d1fca120c27583cd0bb200840068ff30bb6191c099868900063f841e8882d110a1aa435886e900fa08f47f74055806200347f9934b2bed00c67f58fe9004200347f985db000616fc2f885f50bde17cc18785970c7a3f9c69380f51fe20b94243845d183a193462a934b182100360018fe10c0600c400686470c9e01547f28471277e3fac0008021010601dc5f68ff5010216fc37387490e7e33d42dd8d2680ef003402a8fe508fe3b7c7f593bf08e2000c32786470062180c7f0802100ee020c7fa80810dce33d45eb918d05220e3c9154083801a01547f2847f1dbe3fac9df84710062018c3a780831fc6046c56d8261231a0aac7e7405580aa1d3c014800c80ab000401085d70006003422b8ff10c9e191c02a8fe11fea020437384eb0e921cfc1e8882d1056221443f86a906e20eb41658fb6810303a43018ff505ca455c5f6945880ff000c38e8a1119d1003602a804f1fca175c01880031fc23fac000800d1dbe1434416882b110a21fc03f80e101063fd404091570ea63fc427580868103020414140838e9a1d3c7f881991fc502067fa82e50dce1aac1c685ad06e901fe0018fe1002e018c95a831f00fa1eaa006c00100aa013c7f280031fc2003405f8ff5002e1b9c0a88f5280ab00c47f580551dbe11a422f8fe505123fa202ac45900063f84000800d017e3fd400b92b5063e0aec3d540319fd6193400a80210cde180c0018fe100aa3fc40418fe508ce19fc03f80051d2e0a3412180311676257c21285e7085d01fe32680551fe2020c7f284671fde5a5426f8cbe80ab193402a8fe50bc6013c040847d1dbd015600a80031fc2015422d84691fd23b7c23b822b00fd01561e7864d002a008430180031fc219fc3438089000a3fbc375808f047e3edc02a834f0aaa) (q (ReplayFast.packedGroup 6 0x2402592b50031004e006800f0e9e000c49c8013002e00f4085801b0ea61cfc3a48007003a191c02a87770dde00fc11e84830366007c010c0052b8d007e7758777000e000c7ff9043207e3f0c2ec84eb275220a441587ff10fe0b2c82080fd005a099c34487c9163e40a436f841303a500760038003001254ac45185a1005607746ca839a8037003c3a987490c9e4b4c0044011858e097c1e38754801f000c0078cf30022002495a84f700310046001800f001a001c22b864f0732006c39380270e5a078c1598011003e205c11682308037003c00387550f26050a007c00d0d2e1ce4007801d08b20052007c0530039003600793390042003400d8003092a077a010c00f000612fa00dc00f0a6a005a007c00d0006003c00d86a5018e2c6c3a7915c803700340018815182d00360068007014a050a006c01b001900562f08014803b178400b8007009a18fa006c017003a107c0018fff001a410c7e1829d2081007600195c7000e20540a184bf1635005e00e80170bb6001c0018231028600844268d6b00d50086003814300061eca00ec017000e189c5088017001e006c0018040802f0084001808d1422002400e80070512006c00b800308ea009401889b5001a06fc15e9027209e137c03f40318036000c38e8030804b006c001871d2002000c7fc900709ca2964802401d9422002400d8003002e001c05c918d00160b4c8ab816b02ea151200bc017003a5604156800700062844004814308ae22c200ec10b021e007402e8003072a003a00ec10f0216001c001816d00ca05ba00bc0170046284400480070006475409d820702da01e4085823100b610d405284c6802f005c001801d025604ec107816c803b082400bc003011a003e00380430e92002400280030e7e013c3a7800f015637b422b8075016a038c00b8eea801f0084021873f0e920024323864f273619ac02b804880130024002800e8033019c775400f8012001c00e88fd1902011400785db0832476c013807100320762007c01b0012007429b801d000e136402f8007003a018426c8009001e01140018143071a00dc012806700a20ca43fd8059200d00de0038045000602ec01b8eea807f001c02f401d800e000c03e8007007e001c77580030a5e0cba004c0450036001c001808d00121c740368eeb037e0072036c01b0006001c04680090e3a050c4dd81bf004b01b40708bc1013a009203ec52f09ed011600184f71376008a021c0070089005e0218bb48003000400b407b800258e203bc0011a910066000801880eb09bc045407184de0482037c001041901ae000806a80db000404f40678002068a031c0012d310186000838a80ab09bc182405384de13b2028c0010415013e13780ee809b09bc1fa404b80021112024c26f044d010e00080cc807f0004646403b80022c8201cc001116d00de00084b2806709bc4a7402f84de2602016c26f0f59009e13780c2804b000453140238002001c14a4021800e08c200ec0012719002e00380010015006e00380030e9e089200ac0350e9a00542ce8c8f0132185200ac06301c21ce43a687430d4a001c00185170ba254ac640863f0b561b0c0168c9300ce086c0fc8c6f080630b443540078d0a008c00e812d00464b8c01285e10d0a193400e8615004a178400a80210d0e19fc2ad8643003600743a680230c9a1ce44a7850b014e001a012c027004a1a14326801d005e273c0c2402f8d0a008c00e812c805b013c09640278d0a008c326801d0852003c21240258d0a008c00e85e30259008e326801d0cfe006c016854b093a009400a80030046008401781e5004e4672017c01b005a152c012801d0cfe127400a824b0046000c3a68547062a01440a0832f012e3282011c64d004600b63cd92d30e7a000c0ef86430c92005401095e1097e19fc4f88c46804b00743974023803600742a5865f002a092c18d80030f1e024400e939b002a008411c865f0c921cac4f880b08037193400e801b0cbe12740ee939b12ee000c3c7803724920a2a00dc023002a193403180bf04d2006c34280230c9a178400e86148047006c342801d0c92193430a8023002a193405f86870036499c00186850e3a37b4658402380361a14001871d1bda007400a802308422ed452e864d110e324a011c01b0d0a000c38e8ded079e008c0a2401b800a000c01283cf011a1934027800f0046006c3a6903e804b1a14012402b856e24e440a8cf302160b22012c0031c0200742128015005a193459e80c915ea00540108003167602840128b3104da05143c492f704ca5832012c4bf1685007600e80150042000c324864d0f1e190c22080250cbe00ac14680611ce21452015c0050039009600e864d0882000c01280050519009600e8649134a39c42d7401d80060074326802f0cfe00ac012808d00ae102c2fd859701d50096015867f004a193400e801500ba01d4b5094c68057009400a867f003a1a1401080030f1e09b41f1802b07e62bec21982e522ae00c60df8c1a805719fc1f1878f005e193400a8003011a015c160840b0b7e17ec2cb836f012600aa017c025002a00841fb867f059900ae0d08086804b0094001808d002a02b469c8057004219243c786430c3e1cac2cc869c804b00740018015011a0f0c965803b10ca14fc69c85250d0a507c2df85fb07c6165c21c809302ee) (ReplayFast.packedGroup 3 0x104c20a85bb000208c403b803304e23772008c00322ad003e00387430e920042006c007000a02ac00b800d001e1d0c008c78d0205003e00680090c8e193c00380050156005c001800f08260044017810280231a5c39c8052801f0024006800308ae116400a8010801b001c00280090006115c005874f02860ed403991fb09a600e2002c00f000e017c006800f00260064323801b0ea61cfc3a4874f002e001c001800500c600ec11e901d00aa588c3bb86ef003a40fc7ff83a32086025403490410d1200b200ec0030041001600780130ea63bac0379339002e14dc007873f0e92005c0038003000a1a8c1d84019800e))) (q (ReplayFast.packedGroup 2 0x60008003097e008a000c009006a003400b8003002205ac0dc8003001a001c00280ab0012115c0058483002205ac00b81590002003c0098015000605ac002800b002e001c01c84d3075e011c08a827b1279005600b841f000647a2009c007000a02ac005812c80031cfc00380ab001e0024323864f0006) (q (ReplayFast.packedGroup 1 0x2c00487490c9e191c0018457000e22c40b98231273611846c8400b800e0592002c0290011000600080070d7100060028017000e0004169853300f5) (ReplayFast.packedGroup 0 0xc01184bf000e050c00280010e9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39863 : (runProg 6 (evenMask 217) (s39863,get4 s39863 0) p39863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h76 h82 h84 h86 h88 h104 h106 h118 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R (R Z7233 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R Z4664 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1810,Z5521,Z1810,Z1810⟩,⟨Z2645,(R Z6424 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R Z7613 u104 104),(R u1 Z200 1)⟩,⟨Z1181,(R (R Z5063 u36 36) u84 84),Z1181,Z1181⟩,⟨(R u118 Z1970 118),(R Z5736 u106 106),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u88 Z2892 88),(R (R Z6714 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z415 1),Z4172,(R Z7749 u104 104),(R u1 Z415 1)⟩,⟨Z1371,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1371,Z1371⟩,⟨Z2223,Z5903,Z2223,Z2223⟩,⟨Z3107,Z6974,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z647 79),(R Z4430 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,(R Z5331 u86 86),Z1529,Z1529⟩,⟨Z2389,Z6148,Z2389,Z2389⟩,⟨(R u127 Z3262 127),Z7115,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R (R Z7252 u18 18) u82 82),(R u65 Z29 65)⟩,⟨Z922,Z4754,Z922,Z922⟩,⟨(R Z1865 u104 104),(R Z5555 u48 48),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2695 u84 84),Z6540,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z263,Z3864,Z7649,Z263⟩,⟨Z1261,(R Z5105 u36 36),Z1261,Z1261⟩,⟨Z2033,(R (R (R Z5770 u36 36) u48 48) u106 106),Z2033,Z2033⟩,⟨(R u113 Z2958 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4238 u48 48) u84 84),(R Z7799 u104 104),(R Z483 u12 12)⟩,⟨Z1401,(R (R Z5237 u36 36) u84 84),Z1401,Z1401⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z5991,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3123,(R Z6994 u104 104),Z3123,Z3123⟩⟩,⟨⟨Z702,(R Z4500 u48 48),Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5366 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2504 u104 104),(R (R Z6190 u18 18) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,(R Z7157 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R (R (R Z7275 u18 18) u82 82) u104 104),(R u65 Z68 65)⟩,⟨Z980,(R (R Z4789 u36 36) u86 86),Z980,Z980⟩,⟨Z1900,(R Z5608 u36 36),Z1900,Z1900⟩,⟨(R u113 Z2745 113),Z6591,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4002,Z7688,(R Z298 u86 86)⟩,⟨Z1295,(R Z5148 u36 36),Z1295,Z1295⟩,⟨(R Z2130 u106 106),Z5802,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3015 u106 106),(R Z6856 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4286 u86 86) u106 106),Z7839,(R u79 Z551 79)⟩,⟨(R u76 Z1439 76),(R (R Z5272 u36 36) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2313,(R (R Z6036 u18 18) u82 82),Z2313,Z2313⟩,⟨(R u126 Z3213 126),(R Z7021 u104 104),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z718,(R Z4558 u36 36),Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5388 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6214 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R (R Z7180 u18 18) u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,Z7340,(R u65 Z130 65)⟩,⟨Z1084,(R Z4872 u48 48),Z1084,Z1084⟩,⟨Z1929,(R Z5663 u36 36),Z1929,Z1929⟩,⟨(R u127 Z2841 127),(R Z6652 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,(R Z4122 u84 84),(R Z7717 u104 104),Z353⟩,⟨Z1333,(R Z5175 u106 106),Z1333,Z1333⟩,⟨Z2148,(R Z5840 u106 106),Z2148,Z2148⟩,⟨Z3073,(R (R Z6905 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z608 76),Z4340,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1495,(R (R Z5299 u48 48) u84 84),Z1495,Z1495⟩,⟨Z2347,Z6091,Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R (R Z7048 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4610,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1761,(R Z5447 u106 106),Z1761,Z1761⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6260,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3503,(R (R Z7215 u18 18) u82 82),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R (R Z7238 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4684,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1815,(R Z5532 u36 36),Z1815,Z1815⟩,⟨(R Z2668 u36 36),Z6464,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,Z7635,(R u65 Z225 65)⟩,⟨(R u88 Z1228 88),(R Z5071 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1983,(R Z5748 u48 48),Z1983,Z1983⟩,⟨Z2912,Z6727,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z4184,Z7754,(R u65 Z437 65)⟩,⟨Z1382,(R Z5222 u84 84),Z1382,Z1382⟩,⟨Z2230,Z5939,Z2230,Z2230⟩,⟨Z3111,Z6978,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z658 79),(R Z4444 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u126 Z1536 126),(R (R Z5336 u48 48) u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6156,Z2401,Z2401⟩,⟨(R u63 Z3271 63),Z7122,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R (R (R Z7258 u18 18) u82 82) u104 104),(R u65 Z34 65)⟩,⟨Z943,Z4763,Z943,Z943⟩,⟨(R Z1869 u104 104),(R (R Z5568 u48 48) u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2699 u84 84),Z6551,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z272,Z3880,Z7662,Z272⟩,⟨Z1268,Z5115,Z1268,Z1268⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z5775 u36 36) u48 48),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R Z2986 u62 62),(R (R Z6760 u18 18) u82 82),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z491,(R Z4254 u86 86),Z7807,Z491⟩,⟨Z1409,(R Z5247 u84 84),Z1409,Z1409⟩,⟨(R u76 Z2275 76),Z6007,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6998,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z706,(R Z4516 u36 36),Z706,Z706⟩,⟨(R Z1627 u24 24),(R (R Z5374 u36 36) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2512 49),(R (R Z6196 u18 18) u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3324,Z7162,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R (R Z7282 u18 18) u82 82),(R u1 Z91 1)⟩,⟨Z1025,(R Z4797 u86 86),Z1025,Z1025⟩,⟨Z1911,(R Z5618 u106 106),Z1911,Z1911⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6608,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨(R u15 Z309 15),Z4014,Z7692,(R u15 Z309 15)⟩,⟨Z1304,(R Z5155 u36 36),Z1304,Z1304⟩,⟨Z2135,(R Z5812 u48 48),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6870,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4296 u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1470,(R Z5277 u84 84),Z1470,Z1470⟩,⟨Z2327,Z6059,Z2327,Z2327⟩,⟨(R u126 (R u118 Z3218 118) 126),Z7027,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨Z722,(R Z4568 u36 36),Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z6219 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3415,(R (R Z7184 u18 18) u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3735,Z7374,(R Z164 u36 36)⟩,⟨Z1141,Z4878,Z1141,Z1141⟩,⟨Z1937,(R Z5688 u106 106),Z1937,Z1937⟩,⟨(R u127 Z2850 127),Z6660,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4132,Z7723,(R Z377 u24 24)⟩,⟨(R Z1338 u82 82),(R Z5188 u48 48),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2152,(R (R Z5848 u48 48) u106 106),Z2152,Z2152⟩,⟨Z3087,(R (R Z6909 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z612 76),Z4358,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1500,(R Z5305 u84 84),Z1500,Z1500⟩,⟨Z2357,Z6108,Z2357,Z2357⟩,⟨(R u127 Z3250 127),Z7058,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4628,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1786 u36 36),(R Z5484 u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),Z6283,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,(R (R Z7219 u18 18) u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7242 u18 18) u82 82),(R u65 Z21 65)⟩,⟨Z811,Z4700,Z811,Z811⟩,⟨Z1848,(R Z5543 u36 36),Z1848,Z1848⟩,⟨(R Z2673 u36 36),Z6476,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,Z7639,(R u65 Z233 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5077 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2016,(R Z5758 u36 36),Z2016,Z2016⟩,⟨(R u113 Z2940 113),Z6747,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4202 u84 84),Z7759,(R u65 Z447 65)⟩,⟨Z1390,(R Z5226 u84 84),Z1390,Z1390⟩,⟨Z2238,Z5960,Z2238,Z2238⟩,⟨Z3115,Z6983,Z3115,Z3115⟩⟩,⟨⟨Z671,Z4470,Z671,Z671⟩,⟨(R u126 Z1545 126),(R (R Z5348 u48 48) u86 86),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6172 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7131,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7266 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z963,(R Z4770 u84 84),Z963,Z963⟩,⟨Z1874,(R Z5581 u48 48),Z1874,Z1874⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6568,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z284,Z3885,(R Z7670 u104 104),Z284⟩,⟨Z1285,(R Z5131 u106 106),Z1285,Z1285⟩,⟨Z2084,(R (R Z5784 u36 36) u48 48),Z2084,Z2084⟩,⟨(R Z2990 u62 62),Z6818,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4266 u86 86),(R Z7822 u104 104),(R Z510 u106 106)⟩,⟨(R u76 Z1423 76),(R (R Z5258 u36 36) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2285,Z6015,Z2285,Z2285⟩,⟨(R u127 Z3163 127),Z7010,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4524,Z710,Z710⟩,⟨(R Z1631 u24 24),(R (R (R Z5378 u36 36) u48 48) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2524 49),(R (R Z6202 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z7169,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R (R Z7287 u18 18) u82 82),(R u65 Z115 65)⟩,⟨Z1064,Z4850,Z1064,Z1064⟩,⟨Z1919,(R Z5636 u106 106),Z1919,Z1919⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6616,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4024 u106 106),Z7700,(R u79 Z334 79)⟩,⟨Z1317,Z5160,Z1317,Z1317⟩,⟨Z2140,(R Z5821 u106 106),Z2140,Z2140⟩,⟨(R u127 Z3051 127),(R Z6894 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4308 u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1480,(R (R Z5281 u48 48) u84 84),Z1480,Z1480⟩,⟨Z2338,Z6071,Z2338,Z2338⟩,⟨(R u126 Z3222 126),(R (R Z7038 u18 18) u82 82),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4578 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1733 u36 36),(R (R Z5408 u48 48) u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2540 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R (R Z7190 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3746,Z7423,(R u76 Z172 76)⟩,⟨(R u88 Z1156 88),Z4889,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u118 Z1956 118),(R (R Z5710 u36 36) u106 106),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2880 u54 54),Z6676,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u88 Z385 88),Z4142,Z7731,(R u88 Z385 88)⟩,⟨Z1343,(R (R Z5196 u84 84) u86 86),Z1343,Z1343⟩,⟨Z2156,(R Z5863 u48 48),Z2156,Z2156⟩,⟨Z3095,(R (R Z6914 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z616 76),Z4374,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1505,(R Z5313 u86 86),Z1505,Z1505⟩,⟨(R (R Z2374 u48 48) u62 62),Z6131,(R (R Z2374 u48 48) u62 62),(R (R Z2374 u48 48) u62 62)⟩,⟨(R u127 Z3254 127),Z7101,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4636 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1796,(R Z5499 u48 48),Z1796,Z1796⟩,⟨(R u113 Z2622 113),Z6328,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3533,(R (R Z7223 u18 18) u82 82),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7247 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4714 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1858,(R Z5548 u36 36),Z1858,Z1858⟩,⟨Z2684,Z6496,Z2684,Z2684⟩⟩,⟨⟨Z244,Z3854,(R Z7645 u104 104),Z244⟩,⟨Z1236,(R Z5086 u86 86),Z1236,Z1236⟩,⟨(R Z2025 u104 104),(R Z5763 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,(R (R Z4216 u36 36) u84 84),Z7770,Z455⟩,⟨Z1395,(R Z5230 u84 84),Z1395,Z1395⟩,⟨Z2245,(R (R Z5964 u18 18) u82 82),Z2245,Z2245⟩,⟨Z3119,Z6987,Z3119,Z3119⟩⟩,⟨⟨Z691,Z4482,Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5356 u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2492,(R (R Z6182 u18 18) u82 82),Z2492,Z2492⟩,⟨(R u127 Z3297 127),(R Z7152 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R (R Z7271 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R Z4780 u48 48) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z5599,Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z6583,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3982 u84 84),Z7677,(R Z294 u86 86)⟩,⟨Z1289,Z5139,Z1289,Z1289⟩,⟨Z2109,(R Z5792 u48 48),Z2109,Z2109⟩,⟨(R u126 Z3002 126),Z6826,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4278 u86 86),(R Z7829 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1430 76),(R Z5266 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2289 u106 106),Z6031,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 (R u118 Z3208 118) 126),Z7015,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨Z714,(R Z4540 u48 48),Z714,Z714⟩,⟨(R u88 Z1649 88),(R (R Z5383 u86 86) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2528 113),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R (R Z7176 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,Z7298,(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z4863 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1924,(R Z5653 u36 36),Z1924,Z1924⟩,⟨(R u63 Z2826 63),(R Z6636 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4034 u48 48),Z7708,(R u79 Z343 79)⟩,⟨Z1324,Z5167,Z1324,Z1324⟩,⟨Z2144,(R Z5832 u48 48),Z2144,Z2144⟩,⟨(R u127 Z3062 127),Z6900,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4326,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1491,(R Z5290 u84 84),Z1491,Z1491⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨(R u63 Z3233 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4596 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1737,Z5419,Z1737,Z1737⟩,⟨(R u49 Z2549 49),Z6244,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R (R Z7197 u18 18) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3773,Z7575,(R u76 Z182 76)⟩,⟨(R u88 Z1162 88),(R Z4899 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u118 Z1960 118),(R Z5721 u48 48),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2884 u24 24),Z6688,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 Z396 88),Z4156,Z7743,(R u88 Z396 88)⟩,⟨Z1364,(R (R Z5200 u84 84) u86 86),Z1364,Z1364⟩,⟨Z2212,Z5882,Z2212,Z2212⟩,⟨Z3100,Z6941,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z622 15),Z4404,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,(R Z5327 u86 86),Z1512,Z1512⟩,⟨(R u126 Z2382 126),Z6139,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3258 127),(R Z7111 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4652 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1800,Z5512,Z1800,Z1800⟩,⟨(R u113 Z2633 113),Z6411,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R (R Z7228 u18 18) u82 82),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,(R (R Z7234 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R Z4668 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1812,(R Z5522 u36 36),Z1812,Z1812⟩,⟨Z2647,Z6428,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3800,Z7622,(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),(R Z5064 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z1972 u104 104),(R Z5739 u48 48),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u118 Z2896 118),Z6719,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4174 u48 48),(R Z7750 u104 104),(R u1 Z423 1)⟩,⟨Z1375,(R (R Z5206 u84 84) u86 86),Z1375,Z1375⟩,⟨Z2224,Z5911,Z2224,Z2224⟩,⟨Z3108,(R Z6975 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),(R Z4432 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u126 Z1530 126),(R Z5332 u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),Z6151,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3263 127),Z7117,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R (R Z7253 u18 18) u82 82),(R u65 Z30 65)⟩,⟨Z924,(R Z4758 u36 36),Z924,Z924⟩,⟨(R Z1866 u104 104),(R Z5562 u48 48),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2696 u84 84),(R Z6544 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z267,Z3866,Z7651,Z267⟩,⟨Z1262,Z5106,Z1262,Z1262⟩,⟨Z2034,(R (R Z5771 u36 36) u106 106),Z2034,Z2034⟩,⟨Z2961,(R (R (R Z6757 u18 18) u82 82) u104 104),Z2961,Z2961⟩⟩,⟨⟨Z484,(R (R Z4240 u48 48) u84 84),(R Z7800 u104 104),Z484⟩,⟨Z1403,(R Z5238 u84 84),Z1403,Z1403⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z5995,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3124,Z6995,Z3124,Z3124⟩⟩,⟨⟨Z703,Z4502,Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5369 u48 48) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2505 u104 104),(R (R Z6192 u18 18) u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R (R (R Z7277 u18 18) u82 82) u104 104),(R u65 Z70 65)⟩,⟨Z990,(R Z4790 u86 86),Z990,Z990⟩,⟨Z1901,(R (R Z5610 u36 36) u106 106),Z1901,Z1901⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6600,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R Z299 u86 86),Z4008,Z7689,(R Z299 u86 86)⟩,⟨Z1298,(R (R Z5150 u36 36) u106 106),Z1298,Z1298⟩,⟨(R Z2131 u106 106),(R Z5803 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4288 u86 86) u106 106),Z7841,(R u79 Z555 79)⟩,⟨(R Z1442 u84 84),(R (R (R Z5273 u36 36) u48 48) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2318,Z6039,Z2318,Z2318⟩,⟨(R u126 (R u118 Z3214 118) 126),Z7022,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨Z719,(R Z4560 u36 36),Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5393 u48 48) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6215 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z139,Z3726,Z7356,Z139⟩,⟨(R (R Z1100 u24 24) u54 54),Z4874,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1931,(R (R Z5665 u36 36) u106 106),Z1931,Z1931⟩,⟨(R u127 Z2846 127),Z6655,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z357,(R Z4126 u86 86),Z7718,Z357⟩,⟨(R Z1335 u82 82),(R Z5179 u48 48),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2149,(R (R Z5843 u48 48) u106 106),Z2149,Z2149⟩,⟨Z3082,(R (R Z6906 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z609 76),(R Z4344 u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1496,(R Z5300 u84 84),Z1496,Z1496⟩,⟨Z2348,(R (R Z6102 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4612,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1762 u106 106),(R Z5464 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6272,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3505,(R (R Z7216 u18 18) u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R (R Z7239 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z4688,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,(R Z5535 u106 106),Z1817,Z1817⟩,⟨(R Z2670 u36 36),(R Z6468 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7636 u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5073 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2001,(R (R Z5754 u36 36) u106 106),Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4190 u84 84) u86 86),Z7755,(R u65 Z440 65)⟩,⟨Z1387,(R Z5223 u84 84),Z1387,Z1387⟩,⟨Z2235,Z5955,Z2235,Z2235⟩,⟨Z3112,Z6979,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z659 79),(R Z4454 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1538,(R Z5337 u86 86),Z1538,Z1538⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6159,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),Z7123,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R Z7260 u18 18) u82 82),Z35⟩,⟨Z960,(R Z4764 u48 48),Z960,Z960⟩,⟨(R Z1870 u104 104),(R Z5569 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2700,Z6552,Z2700,Z2700⟩⟩,⟨⟨Z275,Z3881,(R Z7667 u104 104),Z275⟩,⟨Z1274,(R Z5120 u106 106),Z1274,Z1274⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5777 u36 36),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R Z2987 u62 62),(R (R Z6761 u18 18) u82 82),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4256 u86 86),Z7808,(R u76 Z496 76)⟩,⟨Z1412,(R (R Z5248 u36 36) u84 84),Z1412,Z1412⟩,⟨Z2276,Z6008,Z2276,Z2276⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7000,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z707,Z4518,Z707,Z707⟩,⟨(R Z1628 u24 24),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2514 49),(R (R Z6198 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z7163,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R (R Z7283 u18 18) u82 82),(R u1 Z92 1)⟩,⟨Z1027,(R Z4816 u36 36),Z1027,Z1027⟩,⟨Z1912,Z5623,Z1912,Z1912⟩,⟨(R u118 Z2791 118),Z6611,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4016,Z7693,(R u15 Z320 15)⟩,⟨Z1307,Z5157,Z1307,Z1307⟩,⟨Z2137,(R Z5817 u106 106),Z2137,Z2137⟩,⟨(R u127 Z3045 127),Z6873,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4298 u48 48) u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1471,(R (R Z5278 u84 84) u106 106),Z1471,Z1471⟩,⟨Z2328,Z6063,Z2328,Z2328⟩,⟨(R u126 Z3219 126),Z7030,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z723,(R Z4572 u36 36),Z723,Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5401 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R (R Z7185 u18 18) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3739,Z7385,(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1150 u24 24),(R Z4879 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1939,(R (R Z5689 u48 48) u106 106),Z1939,Z1939⟩,⟨(R u127 Z2852 127),Z6663,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4134,Z7724,(R Z378 u24 24)⟩,⟨(R Z1339 u82 82),(R (R Z5193 u84 84) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2153,(R Z5853 u48 48),Z2153,Z2153⟩,⟨Z3091,(R (R (R Z6910 u18 18) u82 82) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z613 76),Z4360,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1501,(R (R Z5307 u48 48) u84 84),Z1501,Z1501⟩,⟨Z2366,Z6120,Z2366,Z2366⟩,⟨(R u127 Z3251 127),Z7062,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4630,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),(R Z5489 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),Z6300,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3527,(R (R (R Z7220 u18 18) u82 82) u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7243 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4704,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1852,(R (R Z5544 u36 36) u106 106),Z1852,Z1852⟩,⟨Z2678,Z6482,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z237 65),Z3843,Z7640,(R u65 Z237 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5078 u36 36) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2019,(R Z5759 u36 36),Z2019,Z2019⟩,⟨(R u113 Z2943 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4206 u84 84),Z7760,(R u65 Z449 65)⟩,⟨Z1392,(R Z5227 u84 84),Z1392,Z1392⟩,⟨Z2240,(R (R Z5961 u18 18) u82 82),Z2240,Z2240⟩,⟨Z3116,Z6984,Z3116,Z3116⟩⟩,⟨⟨Z688,(R Z4474 u36 36),Z688,Z688⟩,⟨(R Z1547 u86 86),(R Z5350 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6174 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7132,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z7267 u18 18) u82 82),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R Z4774 u36 36) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,(R Z5582 u48 48),Z1885,Z1885⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6571,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z286,Z3886,(R Z7672 u104 104),Z286⟩,⟨Z1286,(R Z5134 u48 48),Z1286,Z1286⟩,⟨Z2104,(R Z5786 u36 36),Z2104,Z2104⟩,⟨(R Z2991 u62 62),Z6819,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z512,(R Z4270 u86 86),(R Z7823 u104 104),Z512⟩,⟨Z1424,(R Z5259 u84 84),Z1424,Z1424⟩,⟨(R u76 Z2286 76),Z6016,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3164 127),Z7011,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,Z4534,Z711,Z711⟩,⟨(R u88 Z1643 88),(R (R Z5379 u36 36) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2525 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z7171,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3699,(R (R Z7289 u18 18) u82 82),(R u65 Z116 65)⟩,⟨Z1065,(R Z4855 u48 48),Z1065,Z1065⟩,⟨Z1920,(R Z5639 u48 48),Z1920,Z1920⟩,⟨Z2806,Z6619,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z4026,(R Z7705 u104 104),(R u79 Z335 79)⟩,⟨Z1318,(R Z5161 u48 48),Z1318,Z1318⟩,⟨Z2141,Z5823,Z2141,Z2141⟩,⟨(R u127 Z3056 127),Z6895,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4314,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1481,(R Z5282 u84 84),Z1481,Z1481⟩,⟨Z2339,Z6072,Z2339,Z2339⟩,⟨(R u126 (R u118 Z3223 118) 126),(R (R Z7040 u18 18) u82 82),(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4580 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1734 u36 36),(R Z5410 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2541,(R (R Z6230 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3456,(R (R Z7191 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z174,Z3756,Z7429,Z174⟩,⟨(R u88 Z1158 88),(R Z4890 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1957,(R (R Z5713 u36 36) u48 48),Z1957,Z1957⟩,⟨(R (R Z2881 u24 24) u54 54),Z6678,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z390,Z4146,Z7740,Z390⟩,⟨Z1344,(R (R Z5197 u84 84) u86 86),Z1344,Z1344⟩,⟨Z2189,(R Z5864 u48 48),Z2189,Z2189⟩,⟨Z3096,(R (R Z6916 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z617 76),(R Z4382 u36 36),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1506,(R (R Z5317 u36 36) u86 86),Z1506,Z1506⟩,⟨Z2376,Z6132,Z2376,Z2376⟩,⟨(R u127 Z3255 127),Z7106,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4640,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1797,Z5509,Z1797,Z1797⟩,⟨(R u113 Z2623 113),Z6331,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R (R Z7224 u18 18) u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R (R Z7249 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4716 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1859,(R Z5549 u36 36),Z1859,Z1859⟩,⟨Z2687,Z6519,Z2687,Z2687⟩⟩,⟨⟨Z247,Z3858,Z7646,Z247⟩,⟨Z1257,(R Z5095 u106 106),Z1257,Z1257⟩,⟨(R Z2027 u104 104),(R (R Z5764 u36 36) u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,(R Z4218 u84 84),Z7787,Z459⟩,⟨Z1396,(R (R Z5231 u48 48) u84 84),Z1396,Z1396⟩,⟨(R (R Z2263 u36 36) u48 48),Z5968,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3120,Z6988,Z3120,Z3120⟩⟩,⟨⟨Z692,(R Z4488 u106 106),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5359 u48 48) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2501 u104 104),(R (R Z6184 u18 18) u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3298 127),(R Z7153 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R (R (R Z7272 u18 18) u82 82) u104 104),(R u65 Z63 65)⟩,⟨Z969,(R Z4781 u84 84),Z969,Z969⟩,⟨Z1896,(R Z5601 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2739 113),Z6584,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z295,(R Z3986 u86 86),Z7681,Z295⟩,⟨Z1291,(R Z5141 u106 106),Z1291,Z1291⟩,⟨Z2121,(R Z5796 u106 106),Z2121,Z2121⟩,⟨(R u126 Z3004 126),Z6833,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4280 u86 86),(R Z7831 u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1432 76),(R (R Z5268 u36 36) u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨(R u126 Z3210 126),(R Z7016 u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z715,Z4544,Z715,Z715⟩,⟨(R u88 Z1650 88),(R Z5384 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2529 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,(R (R Z7177 u18 18) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7299,(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R (R Z4864 u36 36) u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1925,(R Z5656 u106 106),Z1925,Z1925⟩,⟨(R u127 Z2834 127),(R Z6638 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4036 u48 48),(R Z7713 u104 104),(R u79 Z344 79)⟩,⟨Z1326,(R Z5168 u48 48),Z1326,Z1326⟩,⟨Z2145,(R Z5833 u48 48),Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R (R Z6901 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4332 u36 36),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1492,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1492,Z1492⟩,⟨Z2343,Z6083,Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R (R Z7045 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4604,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1751,(R Z5421 u36 36),Z1751,Z1751⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6248,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3464,(R (R Z7198 u18 18) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3774,(R Z7581 u104 104),(R u76 Z185 76)⟩,⟨(R u88 Z1165 88),(R (R Z5057 u84 84) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u118 Z1967 118),Z5723,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2885 u24 24) u54 54),Z6691,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R Z401 u104 104),Z4160,Z7744,(R Z401 u104 104)⟩,⟨Z1366,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1366,Z1366⟩,⟨Z2217,Z5883,Z2217,Z2217⟩,⟨Z3101,Z6966,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z634 15),(R Z4406 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R Z5328 u86 86),Z1514,Z1514⟩,⟨Z2383,Z6140,Z2383,Z2383⟩,⟨(R u127 Z3259 127),Z7112,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4656 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1801,(R Z5514 u106 106),Z1801,Z1801⟩,⟨(R u113 Z2634 113),Z6412,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R (R Z7229 u18 18) u82 82),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R (R Z7235 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4678 u48 48),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1813,(R Z5525 u106 106),Z1813,Z1813⟩,⟨Z2662,Z6456,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z213 1),Z3823,Z7633,(R u1 Z213 1)⟩,⟨(R u88 Z1217 88),(R (R Z5069 u48 48) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1977,(R Z5743 u48 48),Z1977,Z1977⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6723,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4176 u48 48),(R Z7751 u104 104),(R u1 Z426 1)⟩,⟨Z1376,(R (R Z5212 u36 36) u84 84),Z1376,Z1376⟩,⟨Z2225,Z5915,Z2225,Z2225⟩,⟨Z3109,Z6976,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z656 79),Z4438,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1532,(R (R Z5333 u86 86) u106 106),Z1532,Z1532⟩,⟨(R u126 Z2394 126),Z6152,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3264,Z7118,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R (R Z7254 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z940,Z4759,Z940,Z940⟩,⟨(R Z1867 u104 104),(R Z5566 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2697 u84 84),Z6547,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z269,Z3868,Z7655,Z269⟩,⟨Z1265,(R Z5108 u106 106),Z1265,Z1265⟩,⟨Z2040,(R (R Z5772 u36 36) u106 106),Z2040,Z2040⟩,⟨Z2965,(R (R Z6758 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z486 76),(R Z4244 u84 84),(R Z7802 u104 104),(R u76 Z486 76)⟩,⟨Z1405,(R (R Z5243 u48 48) u84 84),Z1405,Z1405⟩,⟨Z2273,Z5999,Z2273,Z2273⟩,⟨(R u63 Z3140 63),Z6996,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,Z4506,Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5371 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),(R (R Z6194 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z7159,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3666,(R (R Z7278 u18 18) u82 82),(R Z87 u82 82)⟩,⟨(R Z995 u24 24),(R (R Z4792 u86 86) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1905,(R (R Z5613 u36 36) u48 48),Z1905,Z1905⟩,⟨(R u118 Z2782 118),(R Z6604 u104 104),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z300,(R Z4010 u36 36),(R Z7690 u104 104),Z300⟩,⟨Z1300,(R Z5152 u36 36),Z1300,Z1300⟩,⟨(R Z2133 u106 106),(R Z5807 u48 48),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6863 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4290 u86 86),Z7845,(R u79 Z556 79)⟩,⟨Z1447,(R (R Z5274 u36 36) u84 84),Z1447,Z1447⟩,⟨Z2319,Z6043,Z2319,Z2319⟩,⟨(R u126 Z3216 126),Z7023,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z720,(R (R Z4562 u36 36) u106 106),Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5395 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R (R Z6216 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R Z7182 u18 18) u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3727,Z7357,Z141⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R Z4876 u106 106),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨Z1933,(R (R Z5668 u36 36) u48 48),Z1933,Z1933⟩,⟨(R u127 Z2847 127),Z6656,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,(R Z4128 u86 86),Z7720,Z366⟩,⟨(R Z1336 u82 82),(R Z5183 u48 48),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2150,(R Z5845 u106 106),Z2150,Z2150⟩,⟨Z3085,(R (R Z6907 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z610 76),(R Z4354 u48 48),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1497,(R Z5301 u84 84),Z1497,Z1497⟩,⟨Z2353,(R (R Z6103 u18 18) u82 82),Z2353,Z2353⟩,⟨(R u127 Z3248 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4616,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u106 106),(R (R Z5466 u36 36) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2575 113),Z6275,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,(R (R Z7217 u18 18) u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R (R Z7240 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R Z4694 u48 48),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1846,(R Z5538 u48 48),Z1846,Z1846⟩,⟨(R Z2671 u36 36),Z6472,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,Z7637,(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5074 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2002,(R Z5756 u36 36),Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z6738,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4194 u84 84),Z7756,(R u65 Z441 65)⟩,⟨Z1388,(R Z5224 u84 84),Z1388,Z1388⟩,⟨Z2236,Z5956,Z2236,Z2236⟩,⟨Z3113,Z6981,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z660 79),(R Z4456 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u126 Z1539 126),(R Z5341 u86 86),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6168,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7127,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R (R Z7261 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z961,Z4766,Z961,Z961⟩,⟨Z1871,(R Z5573 u48 48),Z1871,Z1871⟩,⟨(R u49 Z2712 49),Z6555,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z277,Z3882,(R Z7668 u104 104),Z277⟩,⟨Z1282,Z5127,Z1282,Z1282⟩,⟨(R Z2053 u36 36),(R (R Z5779 u36 36) u48 48),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2988 u62 62),(R (R Z6763 u18 18) u82 82),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4258 u86 86),(R Z7818 u104 104),(R u76 Z497 76)⟩,⟨(R Z1418 u12 12),(R (R Z5254 u48 48) u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u76 Z2277 76),Z6011,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7008,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z708,Z4520,Z708,Z708⟩,⟨Z1629,(R (R Z5376 u36 36) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2515 49),(R (R Z6199 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,Z7164,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R (R Z7284 u18 18) u82 82),(R u1 Z103 1)⟩,⟨Z1048,Z4817,Z1048,Z1048⟩,⟨Z1917,(R Z5628 u48 48),Z1917,Z1917⟩,⟨(R u126 (R u118 Z2793 118) 126),Z6612,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨(R u79 Z328 79),Z4018,Z7696,(R u79 Z328 79)⟩,⟨(R Z1314 u18 18),(R Z5158 u106 106),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2138,(R Z5818 u106 106),Z2138,Z2138⟩,⟨(R u127 Z3049 127),(R (R Z6884 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4300 u48 48) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1478,(R Z5279 u84 84),Z1478,Z1478⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨(R u126 (R u118 Z3220 118) 126),Z7033,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4574 u36 36) u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5404 u48 48) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R (R Z7187 u18 18) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3741,Z7387,(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),(R Z4883 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1942,(R Z5694 u48 48),Z1942,Z1942⟩,⟨Z2855,Z6672,Z2855,Z2855⟩⟩,⟨⟨Z380,Z4138,Z7726,Z380⟩,⟨(R Z1340 u82 82),(R (R Z5194 u84 84) u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2154,(R Z5857 u48 48),Z2154,Z2154⟩,⟨Z3093,(R (R Z6912 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z614 76),Z4362,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1502,(R (R Z5308 u48 48) u84 84),Z1502,Z1502⟩,⟨(R (R Z2369 u48 48) u62 62),Z6127,(R (R Z2369 u48 48) u62 62),(R (R Z2369 u48 48) u62 62)⟩,⟨(R u127 Z3252 127),Z7063,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4632,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R (R Z5490 u48 48) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),Z6311,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3528,(R (R Z7221 u18 18) u82 82),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R Z7244 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4710 u48 48),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1853,(R Z5545 u36 36),Z1853,Z1853⟩,⟨Z2679,Z6490,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z238 65),Z3847,Z7642,(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5081 u86 86) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2022,(R (R Z5761 u36 36) u106 106),Z2022,Z2022⟩,⟨(R u113 Z2946 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4210 u84 84),Z7762,(R u65 Z450 65)⟩,⟨Z1393,(R (R Z5228 u84 84) u106 106),Z1393,Z1393⟩,⟨Z2241,(R (R Z5962 u18 18) u82 82),Z2241,Z2241⟩,⟨Z3117,(R Z6985 u104 104),Z3117,Z3117⟩⟩,⟨⟨Z689,(R Z4476 u36 36),Z689,Z689⟩,⟨Z1553,(R Z5352 u86 86),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6175 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),Z7133,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7268 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R Z965 u84 84),(R Z4775 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1892,(R Z5591 u106 106),Z1892,Z1892⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6572,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z288,Z3978,Z7673,Z288⟩,⟨Z1287,Z5136,Z1287,Z1287⟩,⟨Z2107,(R Z5789 u106 106),Z2107,Z2107⟩,⟨(R u126 Z2992 126),(R Z6822 u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4274 u36 36) u86 86),(R Z7824 u104 104),(R u15 Z531 15)⟩,⟨(R u76 Z1426 76),(R (R Z5264 u48 48) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2287 76),Z6019,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3165 127),Z7012,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,Z4536,Z712,Z712⟩,⟨(R u88 Z1646 88),(R (R Z5380 u36 36) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2526 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,(R (R Z7173 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3701,(R (R Z7291 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z1069,(R Z4859 u36 36),Z1069,Z1069⟩,⟨Z1922,(R Z5643 u48 48),Z1922,Z1922⟩,⟨(R u63 Z2814 63),Z6628,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4030,Z7706,(R u79 Z340 79)⟩,⟨Z1320,Z5162,Z1320,Z1320⟩,⟨Z2142,(R Z5824 u48 48),Z2142,Z2142⟩,⟨(R u127 Z3057 127),Z6896,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4318,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1482,(R Z5283 u84 84),Z1482,Z1482⟩,⟨Z2340,(R Z6076 u104 104),Z2340,Z2340⟩,⟨(R u126 Z3226 126),(R (R Z7041 u18 18) u82 82),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4584 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1735 u36 36),(R (R Z5412 u48 48) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2543 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R (R Z7194 u18 18) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3763,(R Z7469 u104 104),(R u76 Z176 76)⟩,⟨(R u88 Z1159 88),(R Z4894 u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u118 Z1958 118),(R Z5715 u36 36),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6679,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z391 88),Z4148,(R Z7741 u104 104),(R u88 Z391 88)⟩,⟨Z1355,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1355,Z1355⟩,⟨Z2191,(R Z5869 u48 48),Z2191,Z2191⟩,⟨Z3097,Z6920,Z3097,Z3097⟩⟩,⟨⟨Z618,(R Z4384 u36 36),Z618,Z618⟩,⟨Z1508,(R (R Z5323 u48 48) u86 86),Z1508,Z1508⟩,⟨(R u126 Z2377 126),Z6135,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3256 127),Z7107,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4642,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,Z5510,Z1798,Z1798⟩,⟨(R u113 Z2624 113),Z6335,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3538,(R (R Z7226 u18 18) u82 82),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R (R (R Z7250 u18 18) u82 82) u104 104),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4724,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1860,Z5551,Z1860,Z1860⟩,⟨Z2690,Z6535,Z2690,Z2690⟩⟩,⟨⟨Z261,Z3861,Z7647,Z261⟩,⟨Z1259,Z5103,Z1259,Z1259⟩,⟨(R Z2028 u104 104),(R (R Z5768 u36 36) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z478,(R (R Z4226 u84 84) u106 106),(R Z7797 u104 104),Z478⟩,⟨Z1398,(R Z5232 u84 84),Z1398,Z1398⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z5984,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3121,Z6992,Z3121,Z3121⟩⟩,⟨⟨Z694,Z4494,Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5361 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2502 u104 104),(R (R Z6186 u18 18) u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3299 127),(R Z7154 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R (R (R Z7273 u18 18) u82 82) u104 104),(R u65 Z65 65)⟩,⟨Z978,(R Z4782 u84 84),Z978,Z978⟩,⟨Z1897,(R Z5604 u48 48),Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6587,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3990,Z7684,(R Z296 u86 86)⟩,⟨Z1292,(R Z5144 u48 48),Z1292,Z1292⟩,⟨Z2122,(R Z5797 u106 106),Z2122,Z2122⟩,⟨Z3006,Z6842,Z3006,Z3006⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4282 u86 86),Z7833,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1433,(R (R Z5269 u36 36) u84 84),Z1433,Z1433⟩,⟨Z2300,(R (R Z6034 u18 18) u82 82),Z2300,Z2300⟩,⟨(R u126 (R u118 Z3211 118) 126),(R Z7018 u104 104),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨Z716,(R Z4554 u36 36),Z716,Z716⟩,⟨Z1655,(R (R Z5386 u48 48) u86 86),Z1655,Z1655⟩,⟨(R u113 Z2530 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z7178 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7320,(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),(R Z4866 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1926,(R Z5659 u48 48),Z1926,Z1926⟩,⟨(R u127 Z2837 127),(R Z6640 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4040,(R Z7714 u104 104),(R u79 Z346 79)⟩,⟨Z1327,(R Z5173 u106 106),Z1327,Z1327⟩,⟨Z2146,(R Z5838 u106 106),Z2146,Z2146⟩,⟨Z3068,(R (R Z6902 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z606 76),Z4334,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1493,(R (R Z5295 u84 84) u106 106),Z1493,Z1493⟩,⟨Z2344,Z6084,Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4606 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1759 u106 106),Z5422,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2569 113),Z6255,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,(R (R Z7199 u18 18) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3793,Z7582,(R Z190 u84 84)⟩,⟨Z1171,(R Z5059 u84 84),Z1171,Z1171⟩,⟨Z1968,(R Z5728 u48 48),Z1968,Z1968⟩,⟨(R u118 Z2886 118),Z6700,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z406,(R Z4164 u106 106),Z7745,Z406⟩,⟨Z1369,(R (R Z5202 u84 84) u86 86),Z1369,Z1369⟩,⟨Z2218,(R (R Z5887 u18 18) u82 82),Z2218,Z2218⟩,⟨Z3105,Z6971,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z645 79),(R Z4408 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1517,(R Z5329 u86 86),Z1517,Z1517⟩,⟨(R u126 Z2384 126),(R Z6144 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3260 127),Z7113,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4658 u48 48) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,Z5515,Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6416,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R Z7230 u18 18) u82 82),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R (R Z7237 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4680 u48 48),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1814,(R Z5528 u48 48),Z1814,Z1814⟩,⟨Z2665,Z6460,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3826,Z7634,(R u65 Z221 65)⟩,⟨(R u88 Z1218 88),(R Z5070 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1978,(R Z5747 u48 48),Z1978,Z1978⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6724 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4180,(R Z7753 u104 104),(R u65 Z434 65)⟩,⟨Z1377,(R Z5220 u84 84),Z1377,Z1377⟩,⟨Z2229,Z5931,Z2229,Z2229⟩,⟨Z3110,Z6977,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z657 79),(R Z4442 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u126 Z1533 126),(R Z5335 u86 86),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2396 u106 106),Z6155,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3269 63),(R Z7121 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R (R Z7256 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z941,(R Z4761 u106 106),Z941,Z941⟩,⟨Z1868,(R Z5567 u106 106),Z1868,Z1868⟩,⟨(R Z2698 u84 84),Z6548,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z270,Z3875,(R Z7660 u104 104),Z270⟩,⟨Z1267,(R Z5111 u48 48),Z1267,Z1267⟩,⟨Z2046,(R Z5774 u36 36),Z2046,Z2046⟩,⟨Z2981,(R (R Z6759 u18 18) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u76 Z488 76),(R Z4246 u84 84),Z7804,(R u76 Z488 76)⟩,⟨Z1407,(R Z5245 u84 84),Z1407,Z1407⟩,⟨Z2274,Z6000,Z2274,Z2274⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6997,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z705,(R Z4514 u36 36),Z705,Z705⟩,⟨Z1606,(R (R Z5373 u36 36) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2511 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z7160,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R (R Z7279 u18 18) u82 82),Z88⟩,⟨Z1023,(R (R Z4795 u48 48) u86 86),Z1023,Z1023⟩,⟨Z1906,(R Z5615 u36 36),Z1906,Z1906⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6607,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4012 u36 36),Z7691,(R u15 Z308 15)⟩,⟨Z1301,(R (R Z5153 u36 36) u48 48),Z1301,Z1301⟩,⟨(R Z2134 u106 106),(R Z5811 u48 48),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6865 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4294 u86 86),Z7847,(R u79 Z557 79)⟩,⟨Z1452,(R (R Z5275 u36 36) u84 84),Z1452,Z1452⟩,⟨Z2326,Z6056,Z2326,Z2326⟩,⟨(R u126 (R u118 Z3217 118) 126),Z7026,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨Z721,(R (R Z4564 u36 36) u106 106),Z721,Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5398 u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6218 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R (R Z7183 u18 18) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3729,Z7361,(R (R Z163 u12 12) u36 36)⟩,⟨Z1129,Z4877,Z1129,Z1129⟩,⟨Z1935,(R Z5683 u48 48),Z1935,Z1935⟩,⟨(R u127 Z2849 127),Z6659,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z368,Z4130,Z7722,Z368⟩,⟨Z1337,(R Z5187 u48 48),Z1337,Z1337⟩,⟨Z2151,(R (R Z5847 u48 48) u106 106),Z2151,Z2151⟩,⟨Z3086,(R (R Z6908 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z611 76),(R Z4356 u48 48),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1499,(R (R Z5303 u48 48) u84 84),Z1499,Z1499⟩,⟨Z2355,(R (R Z6104 u18 18) u82 82),Z2355,Z2355⟩,⟨(R u127 Z3249 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4624 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R (R Z5469 u36 36) u48 48),Z1765,Z1765⟩,⟨Z2594,Z6276,Z2594,Z2594⟩,⟨Z3512,(R (R Z7218 u18 18) u82 82),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R (R (R Z7241 u18 18) u82 82) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z794 79),(R Z4696 u48 48),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1847,(R Z5542 u36 36),Z1847,Z1847⟩,⟨(R Z2672 u36 36),Z6474,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,Z7638,(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5076 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2015,(R (R Z5757 u36 36) u48 48),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6742,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4198 u84 84),Z7758,(R u65 Z446 65)⟩,⟨Z1389,(R (R Z5225 u36 36) u84 84),Z1389,Z1389⟩,⟨Z2237,Z5959,Z2237,Z2237⟩,⟨Z3114,Z6982,Z3114,Z3114⟩⟩,⟨⟨Z669,Z4462,Z669,Z669⟩,⟨(R u126 Z1542 126),(R (R Z5342 u36 36) u86 86),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6170 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7129,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R (R (R Z7265 u18 18) u82 82) u104 104),(R u1 Z37 1)⟩,⟨Z962,(R (R Z4768 u84 84) u86 86),Z962,Z962⟩,⟨Z1873,(R Z5577 u48 48),Z1873,Z1873⟩,⟨(R u49 Z2719 49),Z6559,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z282,Z3884,(R Z7669 u104 104),Z282⟩,⟨Z1283,(R Z5128 u36 36),Z1283,Z1283⟩,⟨Z2083,(R (R Z5783 u36 36) u48 48),Z2083,Z2083⟩,⟨Z2989,Z6767,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z499 76),(R Z4262 u86 86),(R Z7819 u104 104),(R u76 Z499 76)⟩,⟨Z1421,(R Z5256 u84 84),Z1421,Z1421⟩,⟨(R u76 Z2278 76),Z6012,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3162 127),(R Z7009 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,Z4522,Z709,Z709⟩,⟨(R Z1630 u24 24),(R (R Z5377 u36 36) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),(R (R Z6200 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3335,Z7166,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R (R Z7286 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z1063,(R Z4822 u48 48),Z1063,Z1063⟩,⟨Z1918,(R (R Z5634 u48 48) u106 106),Z1918,Z1918⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6615,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4022 u106 106),Z7697,(R u79 Z331 79)⟩,⟨Z1315,Z5159,Z1315,Z1315⟩,⟨Z2139,(R (R Z5819 u48 48) u106 106),Z2139,Z2139⟩,⟨(R u127 Z3050 127),Z6889,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4306 u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1479,(R Z5280 u84 84),Z1479,Z1479⟩,⟨Z2330,Z6067,Z2330,Z2330⟩,⟨(R u126 (R u118 Z3221 118) 126),(R (R Z7037 u18 18) u82 82),(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4576 u36 36) u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R Z5406 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2539 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3420,(R (R Z7189 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3745,Z7388,(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z4885 u48 48) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1955,(R Z5708 u36 36),Z1955,Z1955⟩,⟨Z2859,Z6675,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z382 88),Z4140,Z7729,(R u88 Z382 88)⟩,⟨Z1341,(R (R Z5195 u84 84) u86 86),Z1341,Z1341⟩,⟨Z2155,(R Z5858 u48 48),Z2155,Z2155⟩,⟨Z3094,(R (R Z6913 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z615 76),Z4370,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1503,(R Z5310 u84 84),Z1503,Z1503⟩,⟨(R Z2370 u48 48),Z6128,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3253 127),Z7067,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4634 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),(R Z5495 u48 48),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),Z6312,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3531,(R (R Z7222 u18 18) u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7245 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4712 u48 48),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1854,(R (R Z5547 u36 36) u48 48),Z1854,Z1854⟩,⟨Z2681,Z6495,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3848,Z7644,(R u65 Z239 65)⟩,⟨Z1235,(R (R Z5084 u48 48) u86 86),Z1235,Z1235⟩,⟨(R Z2024 u104 104),(R Z5762 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4214 u36 36) u84 84),Z7765,(R u65 Z452 65)⟩,⟨Z1394,(R Z5229 u84 84),Z1394,Z1394⟩,⟨Z2242,(R (R Z5963 u18 18) u82 82),Z2242,Z2242⟩,⟨Z3118,Z6986,Z3118,Z3118⟩⟩,⟨⟨Z690,Z4478,Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5353 u36 36) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6176 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),Z7136,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R (R Z7269 u18 18) u82 82),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R Z4777 u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,(R Z5598 u36 36),Z1893,Z1893⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6580,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z291,Z3980,Z7675,Z291⟩,⟨Z1288,(R Z5138 u36 36),Z1288,Z1288⟩,⟨Z2108,Z5791,Z2108,Z2108⟩,⟨(R u126 Z2998 126),Z6824,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4276 u36 36) u86 86),(R Z7826 u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1427,(R Z5265 u84 84),Z1427,Z1427⟩,⟨(R u76 Z2288 76),Z6028,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3166 127),Z7013,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z713,(R Z4538 u48 48),Z713,Z713⟩,⟨(R u88 Z1647 88),(R Z5382 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2527 113),(R (R (R Z6206 u18 18) u82 82) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R (R Z7175 u18 18) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,Z7297,(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R (R Z4861 u36 36) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1923,(R Z5648 u48 48),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6632 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4032,Z7707,(R u79 Z341 79)⟩,⟨Z1321,Z5163,Z1321,Z1321⟩,⟨Z2143,(R Z5828 u48 48),Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z6897,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4322,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1490,(R (R Z5288 u48 48) u84 84),Z1490,Z1490⟩,⟨Z2341,Z6079,Z2341,Z2341⟩,⟨(R u63 Z3232 63),(R (R Z7042 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4592,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1736 u36 36),(R (R Z5413 u48 48) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2544 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R (R (R Z7195 u18 18) u82 82) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3765,Z7479,(R u76 Z178 76)⟩,⟨(R u88 Z1161 88),(R Z4898 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1959,(R Z5718 u106 106),Z1959,Z1959⟩,⟨(R (R Z2883 u24 24) u54 54),Z6686,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4152 u36 36),Z7742,(R u88 Z393 88)⟩,⟨Z1363,(R (R Z5199 u84 84) u86 86),Z1363,Z1363⟩,⟨Z2210,Z5879,Z2210,Z2210⟩,⟨Z3099,Z6935,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),(R Z4396 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1511,(R Z5325 u86 86),Z1511,Z1511⟩,⟨Z2378,Z6136,Z2378,Z2378⟩,⟨(R u127 Z3257 127),Z7108,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4644,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1799,(R Z5511 u36 36),Z1799,Z1799⟩,⟨(R u113 Z2632 113),Z6407,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,(R (R Z7227 u18 18) u82 82),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R (R Z7251 u18 18) u82 82),(R u65 Z28 65)⟩,⟨Z917,(R Z4751 u84 84),Z917,Z917⟩,⟨Z1864,(R Z5552 u106 106),Z1864,Z1864⟩,⟨Z2694,Z6539,Z2694,Z2694⟩⟩,⟨⟨Z262,Z3862,Z7648,Z262⟩,⟨Z1260,Z5104,Z1260,Z1260⟩,⟨Z2029,(R (R Z5769 u36 36) u106 106),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4234 u84 84),(R Z7798 u104 104),(R Z481 u12 12)⟩,⟨Z1399,(R Z5236 u84 84),Z1399,Z1399⟩,⟨(R (R Z2266 u12 12) u36 36),Z5987,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3122,Z6993,Z3122,Z3122⟩⟩,⟨⟨Z695,(R Z4498 u48 48),Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5363 u36 36) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2503,(R (R Z6188 u18 18) u82 82),Z2503,Z2503⟩,⟨(R u127 Z3300 127),(R Z7155 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R (R (R Z7274 u18 18) u82 82) u104 104),(R u65 Z66 65)⟩,⟨Z979,(R Z4785 u86 86),Z979,Z979⟩,⟨Z1899,Z5606,Z1899,Z1899⟩,⟨(R u113 Z2744 113),Z6588,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3998,Z7686,(R Z297 u86 86)⟩,⟨Z1294,Z5146,Z1294,Z1294⟩,⟨Z2128,(R (R Z5798 u48 48) u106 106),Z2128,Z2128⟩,⟨(R u126 Z3009 126),Z6847,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4284 u86 86),Z7836,(R u79 Z550 79)⟩,⟨(R u76 Z1436 76),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2303,(R (R Z6035 u18 18) u82 82),Z2303,Z2303⟩,⟨(R u126 (R u118 Z3212 118) 126),(R Z7019 u104 104),(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨Z717,(R Z4556 u36 36),Z717,Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5387 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R Z7179 u18 18) u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R Z7336 u104 104),(R u65 Z129 65)⟩,⟨Z1075,(R Z4869 u106 106),Z1075,Z1075⟩,⟨Z1928,Z5661,Z1928,Z1928⟩,⟨(R u127 Z2840 127),(R Z6643 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z4044,(R Z7715 u104 104),Z349⟩,⟨Z1330,(R (R Z5174 u48 48) u106 106),Z1330,Z1330⟩,⟨Z2147,(R (R Z5839 u48 48) u106 106),Z2147,Z2147⟩,⟨Z3071,(R (R Z6904 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z607 76),Z4336,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1494,(R (R Z5296 u84 84) u106 106),Z1494,Z1494⟩,⟨Z2345,Z6087,Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R (R Z7047 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4608 u48 48),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1760 u106 106),(R Z5424 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2570 113),Z6256,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3498,(R (R Z7201 u18 18) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3794,Z7596,Z194⟩,⟨Z1174,(R Z5061 u84 84),Z1174,Z1174⟩,⟨(R u118 Z1969 118),(R (R Z5734 u48 48) u106 106),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6706,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4168,Z7747,(R u1 Z414 1)⟩,⟨Z1370,(R (R Z5203 u84 84) u86 86),Z1370,Z1370⟩,⟨Z2219,Z5895,Z2219,Z2219⟩,⟨Z3106,Z6972,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),Z4422,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1527,(R (R Z5330 u36 36) u86 86),Z1527,Z1527⟩,⟨(R u126 Z2388 126),Z6147,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3261 127),Z7114,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4660 u48 48) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,(R Z5517 u48 48),Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z6420,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,(R (R (R Z7231 u18 18) u82 82) u104 104),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39863 ok39863)
