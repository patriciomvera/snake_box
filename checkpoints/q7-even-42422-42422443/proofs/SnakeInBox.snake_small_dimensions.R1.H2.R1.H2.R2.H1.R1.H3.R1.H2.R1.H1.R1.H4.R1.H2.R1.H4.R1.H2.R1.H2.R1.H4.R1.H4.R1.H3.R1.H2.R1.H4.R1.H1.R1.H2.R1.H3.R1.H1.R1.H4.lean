import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s12767 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1098981670956695612) (lf 90119) (lf 90119)) (lf 16309215443) (lf 8657838145) (lf 1008926169741606952)) (node (lf 86441664369572614215221262) (lf 16980353229) (lf 3277149) (lf 1135030259721961536)) (node (lf 16308953267) (lf 16980517069) (lf 8855139800492854706200) (lf 122606686879764)) (node (lf 12027736550504854511682) (lf 16577650871) (lf 1008892084880736284) (lf 5368807432))) (node (node (lf 5033271307) (lf 2040023) (lf 3457297) (lf 1080966172666970156)) (node (lf 4362346525) (lf 106390194929471084095471648) (lf 3178869) (lf 1008926176720978010)) (node (lf 8120705079) (lf 1974385) (lf 1116976278525018136) (lf 1099000915765919782)) (node (lf 99739700883462732043010058) (lf 16980598971) (lf 1008892084880932892) (lf 134148203380748))) (node (node (lf 10738606222) (lf 138003407855819) (lf 3309875) (lf 927841584031465526)) (node (lf 88859811084653856798556166) (lf 7047274535) (lf 684626312492679184) (lf 134153237332063)) (node (lf 9224227824150620029098) (lf 7986896947) (lf 1080947480969347096) (lf 120952655151172)) (node (lf 51132727140421) (lf 17249050869) (lf 123151745122344) (lf 134148203872268))) (node (node (lf 6107389979) (lf 68725718491165) (lf 3162439) (lf 963880283903017018)) (node (lf 33538124898317) (lf 1117024664621465800) (lf 963880281084444688) (lf 14965440524)) (node (lf 16980091037) (lf 16980549875) (lf 8265105198911463276568) (lf 122609640030288)) (node (lf 44535523155985) (lf 2105567) (lf 136347495432232) (lf 127550328799252)))) (node (node (node (node (lf 1543577607) (lf 1044946171204288580) (lf 1543577607) (lf 1543577607)) (lf 2007251) (lf 17249018097) (lf 1080987063388209192)) (node (lf 1564833) (lf 1826911) (lf 3473761) (lf 981896882375311436)) (node (lf 2007219) (lf 16913350860) (lf 819738698689347608) (lf 122608834625556)) (node (lf 127007486189767) (lf 8121131113) (lf 85766202294300) (lf 846767993437601800))) (node (node (lf 42334217707533) (lf 1843401) (lf 3293461) (lf 131948912050220)) (node (lf 6509830169) (lf 843877) (lf 3449251) (lf 8265123241897275113548)) (node (lf 4362412057) (lf 1657395039200723024) (lf 7527091320773662916632) (lf 1004418177570586674)) (node (lf 129207314800843) (lf 16846250171) (lf 963880281889751068) (lf 1044938474622779404))) (node (node (lf 1243008891927830546) (lf 9224371956933029609626) (lf 3408193) (lf 1135007169977516086)) (node (lf 15436464295) (lf 15638257863) (lf 702640709391581200) (lf 122608163454984)) (node (lf 1548349) (lf 16577880275) (lf 927851484602286104) (lf 134148203995204)) (node (lf 14832738507) (lf 16980549821) (lf 100059853537320) (lf 846774590507466772))) (node (node (lf 1286173) (lf 123709890977997) (lf 3195211) (lf 113263120072768)) (node (lf 16040452267) (lf 1925227) (lf 1135017066924834832) (lf 111057050353676)) (node (lf 1564859) (lf 16980582645) (lf 9150593950447406153752) (lf 127558314950736)) (node (lf 62128917192781) (lf 2023663) (lf 119860189937704) (lf 91264834371622)))) (node (node (node (node (lf 4765048839) (lf 990902974870585418) (lf 4765048839) (lf 4765048839)) (lf 12618104422856248573974) (lf 3219847) (lf 1135039055815114792)) (node (lf 1564827) (lf 778319) (lf 3211625) (lf 981897981886939214)) (node (lf 3691405351) (lf 16175194347) (lf 981868287690604568) (lf 122609640030228)) (node (lf 126457663258823) (lf 1153058410315284712) (lf 1080949679992438812) (lf 1044938474622779400))) (node (node (lf 3154255887) (lf 1646745) (lf 3522845) (lf 123158724870188)) (node (lf 10805813401) (lf 1990887) (lf 3391869) (lf 9298167932724164952142)) (node (lf 1531963) (lf 1974511) (lf 8855256894083166552088) (lf 1004418178241675324)) (node (lf 128657491869899) (lf 14020102025499227619388) (lf 7600977378459460927516) (lf 127550328700940))) (node (node (lf 3691192343) (lf 68725987057755) (lf 3522881) (lf 9150512902146787754038)) (node (lf 7046766631) (lf 16577781959) (lf 918813493921382416) (lf 14965932040)) (node (lf 33539064438813) (lf 16309182643) (lf 1117002668952191000) (lf 111057050402890)) (node (lf 113813078204559) (lf 1056879) (lf 1116992771199516712) (lf 103359462211604))) (node (node (lf 85837127663781805736280076) (lf 14832853149) (lf 3244369) (lf 138551887888448)) (node (lf 16174669969) (lf 1925323) (lf 702645107706527768) (lf 115455096930316)) (node (lf 565315) (lf 16712130803) (lf 85764860084252) (lf 1044950569250971730)) (node (lf 12396716473473078771788) (lf 8658067577) (lf 138551887888424) (lf 909830483788464188)))) (node (node (node (lf 1188972292932182022) (lf 14430036119) (lf 3293449) (lf 1116992771199516716)) (node (lf 1564815) (lf 1827023) (lf 3408241) (lf 981902379933450326)) (node (lf 1107989974220161174) (lf 16040943823) (lf 1134990677302902808) (lf 134148203995156)) (node (lf 15570903238) (lf 8255135803) (lf 8855274910680699322396) (lf 127550328799240))) (node (node (lf 13892968591) (lf 104576584825608357357895706) (lf 3162411) (lf 1008923970718318636)) (node (lf 15100813457) (lf 7047258181) (lf 3359103) (lf 9298167937122211463254)) (node (lf 103916399583387) (lf 17248952553) (lf 918817891968090136) (lf 111057050353732)) (node (lf 44535388921869) (lf 14020102025498824769596) (lf 102258474057768) (lf 1044946171204288524))) (node (node (lf 1677893641) (lf 68725718605853) (lf 3227973) (lf 927843783054721082)) (node (lf 90068884478223274941366282) (lf 13282160193960349040680) (lf 109960826978320) (lf 127550328922120)) (node (lf 68723839311901) (lf 1675405039932162148) (lf 9150503878454858579992) (lf 1044946171204460618)) (node (lf 1071978770998050958) (lf 115457138689183988937637950) (lf 112155286831144) (lf 134148203773972))) (node (node (lf 120958896808090) (lf 16980386013) (lf 3277139) (lf 1135019264605519936)) (node (lf 11289668611578869858322) (lf 15772246187) (lf 7526974227183351070744) (lf 127550328922124)) (node (lf 178125984538690) (lf 16577880279) (lf 918820090991149084) (lf 1098999263142862940)) (node (lf 12470512453668972421186) (lf 8658034785) (lf 1117004865827602472) (lf 891816085681651772))))) (node (node (node (node (node (lf 155655) (lf 108857020432452) (lf 155655) (lf 155655)) (lf 16309248211) (lf 17249050873) (lf 1080983764853276712)) (node (lf 1319067) (lf 14832738461) (lf 3318163) (lf 1117024657037197376)) (node (lf 133053390700723) (lf 138554573144268) (lf 9150287705672744402968) (lf 122606955347988)) (node (lf 12027664488512300269574) (lf 9150697582724241866934) (lf 1080949679992406044) (lf 103358119706632))) (node (node (lf 24740957888523) (lf 1761433) (lf 3490065) (lf 13422297132)) (node (lf 6509830173) (lf 12987084341976450596896) (lf 3277173) (lf 1080987069293920352)) (node (lf 3691323417) (lf 62129856913489) (lf 1134990677302935576) (lf 93464864260138)) (node (lf 99740291179273090748661770) (lf 16846315739) (lf 1080949679992602652) (lf 91264834125836))) (node (node (lf 3422724115) (lf 9224371956933029675210) (lf 3359035) (lf 1008906378532094006)) (node (lf 88859811120682653817520134) (lf 6912794663) (lf 8264825971336519286800) (lf 14965374984)) (node (lf 9224227824150620029082) (lf 8255332403) (lf 1116976278525181976) (lf 122610311200836)) (node (lf 44535388872717) (lf 17249050845) (lf 131948911886376) (lf 846767993437601812))) (node (node (lf 12550643867) (lf 12839492374438441861196) (lf 3227975) (lf 1135017069743407162)) (node (lf 164930771066892) (lf 136355549880550) (lf 981894679593959440) (lf 122607492284428)) (node (lf 138551150198940) (lf 16980549875) (lf 8265123213309972791320) (lf 120952655151184)) (node (lf 62128917192783) (lf 2056439) (lf 138546787123240) (lf 134148203872276)))) (node (node (node (node (lf 2617319431) (lf 120952453726276) (lf 2617319431) (lf 2617319431)) (lf 2007261) (lf 17248952545) (lf 1117015860944044072)) (node (lf 1826977) (lf 794719) (lf 3490145) (lf 1008918480139583564)) (node (lf 2007229) (lf 16913400012) (lf 83567179005976) (lf 122609103093780)) (node (lf 127008023060679) (lf 16712130793) (lf 109961632120860) (lf 93463857414152))) (node (node (lf 42334217805837) (lf 2040033) (lf 3326229) (lf 136347495432236)) (node (lf 4362346513) (lf 876645) (lf 3187075) (lf 9150593979034708475980)) (node (lf 8120705065) (lf 13577380161132323209296) (lf 7600878297068635340824) (lf 1004423675128807474)) (node (lf 1053962173398221003) (lf 16846119099) (lf 981894680399265820) (lf 111055641018380))) (node (node (lf 151734215417874) (lf 9224371956382669815962) (lf 3440961) (lf 1117002670965456950)) (node (lf 15436529831) (lf 15638257831) (lf 900805697044971536) (lf 6375899144)) (node (lf 35738222026797) (lf 16577880243) (lf 963880281621315608) (lf 1004423676470984774)) (node (lf 14765629642) (lf 16980353213) (lf 109963377033256) (lf 1098976173398310932))) (node (node (lf 15944730714125) (lf 139103322218715) (lf 3260747) (lf 117661166649408)) (node (lf 11745419407) (lf 7181262891) (lf 7896125277042280857616) (lf 122609103093772)) (node (lf 1564855) (lf 2040053) (lf 9298167903037351002136) (lf 134148203995216)) (node (lf 53331750395921) (lf 2023647) (lf 123158724870184) (lf 93463857627178)))) (node (node (node (node (lf 22541666230281) (lf 1044946171204337738) (lf 22541666230281) (lf 22541666230281)) (lf 14430134471) (lf 3285391) (lf 1135043453861691432)) (node (lf 1826971) (lf 1843423) (lf 3309929) (lf 1008919579651211342)) (node (lf 135801968418983) (lf 16175194343) (lf 1008889885857480728) (lf 122610311200788)) (node (lf 126458200129735) (lf 2056315) (lf 900822190524940316) (lf 5369266184))) (node (node (lf 5301739535) (lf 2039961) (lf 3408159) (lf 138551887888428)) (node (lf 10805813393) (lf 1990891) (lf 3416479) (lf 8265123247394833252438)) (node (lf 33539064487979) (lf 17248952553) (lf 9150404799263056248856) (lf 990895278490615868)) (node (lf 1679437) (lf 114852675792889672658288700) (lf 7896125283639350624284) (lf 108857020432396))) (node (node (lf 5838675991) (lf 53332555816989) (lf 3547567) (lf 9150593966940080570422)) (node (lf 57727112241161) (lf 16577781927) (lf 1116971880478474256) (lf 122609640030216)) (node (lf 68723570860061) (lf 9224480056519836713138) (lf 1135017067461705752) (lf 122609103142986)) (node (lf 131405532717199) (lf 1056863) (lf 1135007169977434152) (lf 1044938474622779412))) (node (node (lf 103364831715482) (lf 121510733389981) (lf 3260753) (lf 981896874993221696)) (node (lf 1425552) (lf 1925291) (lf 6862891440528599253016) (lf 122609640030220)) (node (lf 581699) (lf 16712130791) (lf 783712100156768284) (lf 1044957723190165586)) (node (lf 12396644407632502292496) (lf 8658067553) (lf 981896874993221672) (lf 103359462277180)))) (node (node (node (lf 1188972293469052934) (lf 9076798001593970114710) (lf 3326217) (lf 109963645501484)) (node (lf 1826959) (lf 1843297) (lf 3482023) (lf 1008923977697722454)) (node (lf 1107989974220062870) (lf 16040911055) (lf 83567179038744) (lf 134155384815636)) (node (lf 1663051) (lf 16980599027) (lf 109961632284700) (lf 134148203872264))) (node (node (lf 1187857) (lf 121510733439179) (lf 3391789) (lf 918844286823923758)) (node (lf 319523) (lf 7852564549) (lf 3383707) (lf 12818571332)) (node (lf 138001394393259) (lf 1990771) (lf 927825091357048856) (lf 6375997508)) (node (lf 51132458688581) (lf 16980599029) (lf 4295327784) (lf 115454224498700))) (node (node (lf 2214797321) (lf 68725987057741) (lf 3260741) (lf 1008908577555349562)) (node (lf 128655344124075) (lf 13282196222757368004648) (lf 1008885487811166224) (lf 127558314950664)) (node (lf 68723570745373) (lf 1675407238955417700) (lf 9298077831044803428376) (lf 1044957722653294666)) (node (lf 1071978770998018190) (lf 2105595) (lf 113254932676648) (lf 108857020432404))) (node (node (lf 120958896832669) (lf 15101304989) (lf 3424599) (lf 1117005965339246656)) (node (lf 11289920813158002606098) (lf 16980517099) (lf 7600761203478323494936) (lf 127558314950668)) (node (lf 178127595151426) (lf 16577880247) (lf 927827290380107804) (lf 1099000919389798492)) (node (lf 12470404365078690807826) (lf 8658034753) (lf 1135019264605519912) (lf 8117477222917199183932))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 111056043720772) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133055538446547) (lf 17249050865) (lf 1117012562409111592)) (node (lf 1319063) (lf 16980353181) (lf 3408225) (lf 927853686846767180)) (node (lf 1548467) (lf 16913400042) (lf 9297861658262689251352) (lf 6375899156)) (node (lf 12027736546106338197510) (lf 2039929) (lf 1116978477548240924) (lf 5368872968))) (node (node (lf 24740957921293) (lf 15101255881) (lf 3522833) (lf 113254932676652)) (node (lf 2214797329) (lf 17248821469) (lf 3309941) (lf 1135030264822464608)) (node (lf 8120623145) (lf 70926084153425) (lf 819738699360550936) (lf 1004423674591936554)) (node (lf 120410416455883) (lf 16846315707) (lf 918844285615964188) (lf 97861903990796))) (node (node (lf 5570207763) (lf 8191345281055680184474) (lf 3391803) (lf 1080963973643763766)) (node (lf 127005875364007) (lf 16040927463) (lf 9150269686876188377104) (lf 14965440520)) (node (lf 9224227824150619963546) (lf 16577896691) (lf 1134990677303099416) (lf 127550328922180)) (node (lf 51132727140365) (lf 17249050813) (lf 136347495268392) (lf 1098969576328445972))) (node (node (lf 14698127515) (lf 12839366271999406604316) (lf 3260743) (lf 9298167921729048674362)) (node (lf 1433647) (lf 131957033582792) (lf 1008916277358231568) (lf 6375899148)) (node (lf 532543) (lf 2007283) (lf 9150566928849641881624) (lf 122610311200848)) (node (lf 53331750412305) (lf 2056431) (lf 112163608428584) (lf 1099005860212703252)))) (node (node (node (node (lf 4764803079) (lf 127550328799300) (lf 4764803079) (lf 4764803079)) (lf 16376365266) (lf 3162371) (lf 1135030259721961512)) (node (lf 1269911) (lf 778331) (lf 3514795) (lf 1080976074177642572)) (node (lf 16376103090) (lf 7584211023) (lf 109961363652632) (lf 6375997460)) (node (lf 127008023109831) (lf 16712114409) (lf 927827290380140572) (lf 97861903990792))) (node (node (lf 9887797112474236461066) (lf 1843353) (lf 3391773) (lf 112163608428588)) (node (lf 6509830161) (lf 942183) (lf 3219847) (lf 9298167931624653324364)) (node (lf 8120705049) (lf 1657395039200673872) (lf 8043600154838469885976) (lf 1044957721042681906)) (node (lf 128656686547147) (lf 9298289549712696230074) (lf 1008916278163537948) (lf 5369266188))) (node (node (lf 151734483853330) (lf 1810525) (lf 3473729) (lf 8265060179407863906358)) (node (lf 126456052433063) (lf 16040911047) (lf 79167790317584) (lf 14965833736)) (node (lf 35738222026781) (lf 16846315731) (lf 1008916277895102488) (lf 1044943972181205062)) (node (lf 44535523139655) (lf 9445872513900345000124) (lf 918834384642424872) (lf 103358656905236))) (node (node (lf 33537050976269) (lf 14832853197) (lf 3178833) (lf 123158724870208)) (node (lf 16040452263) (lf 1958123) (lf 8265105194513416765456) (lf 6375997452)) (node (lf 1564847) (lf 2072821) (lf 9150666008041444212760) (lf 134155384815696)) (node (lf 62127843418129) (lf 1958079) (lf 131954818023464) (lf 1044928579018293290)))) (node (node (node (lf 9740061028098951421958) (lf 16577650899) (lf 3178761) (lf 100059853537324)) (node (lf 1237135) (lf 1827035) (lf 3285391) (lf 1080977173689270350)) (node (lf 855784546461073558) (lf 16175194319) (lf 1080947480969150488) (lf 127558314950676)) (node (lf 126458200178887) (lf 8389615707) (lf 7600896313666168111132) (lf 108857020432392))) (node (node (lf 11745239183) (lf 1117015867253129368) (lf 3522847) (lf 963882476215304236)) (node (lf 15100813469) (lf 16242262246) (lf 3506557) (lf 8855446079352376918102)) (node (lf 94905178124558541550600218) (lf 1974505) (lf 9297978751853001097240) (lf 1004423675799896124)) (node (lf 44535388921925) (lf 14020102025499227422780) (lf 8265105201110486532124) (lf 111056043720716))) (node (node (lf 12282175639) (lf 68725718605901) (lf 3178821) (lf 9150666024534118629430)) (node (lf 7046766601) (lf 15503777959) (lf 1134986279256391696) (lf 120952655151112)) (node (lf 35738221912093) (lf 2007157) (lf 8043699234030272217112) (lf 945866978798223434)) (node (lf 1071978770998051014) (lf 1007711) (lf 1116994970222805032) (lf 1098981670956531732))) (node (node (lf 120957017759898) (lf 139103053766813) (lf 3162451) (lf 1008918473160097856)) (node (lf 1966254) (lf 16040943787) (lf 702645109048705048) (lf 120952655151116)) (node (lf 614467) (lf 16712130775) (lf 819740897712603164) (lf 1098993765584724050)) (node (lf 12396716473473078771728) (lf 8658067521) (lf 1008918473160097832) (lf 990895278289092668)))) (node (node (node (lf 1188972293469110281) (lf 1843415) (lf 3178765) (lf 927843783054671916)) (node (lf 2214830105) (lf 12987084341976450695248) (lf 3506545) (lf 1117010368754810966)) (node (lf 4362526761) (lf 16040911023) (lf 109961363685400) (lf 122606687125542)) (node (lf 50033081294923) (lf 16980599019) (lf 918820090991345692) (lf 103358119706636))) (node (node (lf 44531361882121) (lf 138003542139091) (lf 3457325) (lf 109963377115190)) (node (lf 352291) (lf 1892455) (lf 3539327) (lf 115461539487826)) (node (lf 138001260109995) (lf 7852679251) (lf 981868287690801176) (lf 14965932100)) (node (lf 42336231399437) (lf 16980599005) (lf 13422133288) (lf 120952453726220))) (node (node (lf 10738671766) (lf 53332555702301) (lf 3293509) (lf 1080966172667019322)) (node (lf 15704899755) (lf 136905372803303) (lf 918844284810657808) (lf 134148203995144)) (node (lf 12685107357) (lf 139104933028083) (lf 9150512885654113337368) (lf 1098989367538212938)) (node (lf 53331750412365) (lf 2105591) (lf 123151745286184) (lf 1098987168514752532))) (node (node (lf 778273) (lf 123709890863261) (lf 3490139) (lf 1008923970718318656)) (node (lf 11289920815357025861650) (lf 16175161549) (lf 8043483061248158040088) (lf 134148203995148)) (node (lf 1459221259950268482) (lf 16577781975) (lf 963856087935942684) (lf 1099005860212703327)) (node (lf 102158438020456222074355730) (lf 8657969249) (lf 1117005965339246632) (lf 990895278289190972))))) (node (node (node (node (node (lf 1006706695) (lf 990902974870536260) (lf 1006706695) (lf 1006706695)) (lf 1810643) (lf 17249050849) (lf 1135026961187029032)) (node (lf 1319055) (lf 9298167940976811278492) (lf 3440993) (lf 963882483865796684)) (node (lf 16443220147) (lf 16108044492) (lf 83565836828696) (lf 14965833748)) (node (lf 118211393167559) (lf 8121147509) (lf 1134992876326158364) (lf 134148203380744))) (node (node (lf 42333143965709) (lf 16711950551) (lf 3178773) (lf 123151745286188)) (node (lf 4362346521) (lf 1153045214564941984) (lf 3252619) (lf 8265105227498765598796)) (node (lf 8120623129) (lf 1657386792662138960) (lf 900819991233216536) (lf 97862910771250)) (node (lf 129206509478091) (lf 16846250203) (lf 927851484870721564) (lf 103359462211596))) (node (node (lf 5570453523) (lf 9224371956933029675162) (lf 3350935) (lf 1116992771199598646)) (node (lf 12215238823) (lf 16577798375) (lf 9297843639466133225488) (lf 122607492284424)) (node (lf 9224227823600260169882) (lf 16846332147) (lf 918844285347528728) (lf 127558314950724)) (node (lf 51132458639373) (lf 16980549853) (lf 138546786959400) (lf 1098971775351734292))) (node (node (lf 14698373275) (lf 15101305051) (lf 3162443) (lf 112163608428608)) (node (lf 11745452199) (lf 136355080093896) (lf 1080973871396290576) (lf 14965833740)) (node (lf 516155) (lf 16980582645) (lf 9298140881439586730008) (lf 127550328922192)) (node (lf 62127843434513) (lf 2056415) (lf 113263120072744) (lf 8560136018197622521894)))) (node (node (node (node (lf 4764852231) (lf 134148203872324) (lf 4764852231) (lf 4764852231)) (lf 12618104422856248672278) (lf 3187075) (lf 1117024657037197352)) (node (lf 1269903) (lf 778327) (lf 3539297) (lf 963883583377424462)) (node (lf 1499191) (lf 7584210991) (lf 918817891967893528) (lf 14965932052)) (node (lf 1035945575865450695) (lf 17249018089) (lf 1008892084880769052) (lf 103359462211592))) (node (node (lf 9887797121270329483274) (lf 2040009) (lf 3490077) (lf 113263120072748)) (node (lf 6510092321) (lf 1925351) (lf 3375485) (lf 8265105228598277226574)) (node (lf 8120508441) (lf 16175194345) (lf 8264961083723387158552) (lf 103360468910140)) (node (lf 128657491853515) (lf 2072701) (lf 1135017067730141212) (lf 120952453627916))) (node (node (lf 151734483877909) (lf 53332555817037) (lf 3506497) (lf 9150503894947532996662)) (node (lf 2751782921) (lf 16040911015) (lf 109960826781712) (lf 5369225224)) (node (lf 68723839311931) (lf 16846315699) (lf 1080973871933161496) (lf 1098987168514957382)) (node (lf 131405532717255) (lf 1056891) (lf 1008906378532012072) (lf 891816085010481172))) (node (node (lf 51129237020685) (lf 16980353243) (lf 3211601) (lf 136352864600128)) (node (lf 8781505959233624260750) (lf 2056427) (lf 702645107438092312) (lf 14965932044)) (node (lf 11806492703664705601568) (lf 8121147479) (lf 9298275989428408090648) (lf 1004423677276291154)) (node (lf 62128917192721) (lf 9445859000902036996286) (lf 136352864600104) (lf 97861904138290)))) (node (node (node (lf 1188963496839159814) (lf 16577650887) (lf 3211529) (lf 109963377033260)) (node (lf 1826967) (lf 1827031) (lf 3375473) (lf 1135020369217814606)) (node (lf 1107989974220161190) (lf 16175194287) (lf 1116976278524985368) (lf 134153237331988)) (node (lf 15638012103) (lf 8389615675) (lf 8264979100320919928860) (lf 111056043720712))) (node (node (lf 13892722831) (lf 51133398278219) (lf 3162407) (lf 1008918473160097836)) (node (lf 10805780625) (lf 7852597349) (lf 3539325) (lf 9150593984532266614870)) (node (lf 103916399648939) (lf 2105585) (lf 109961363849240) (lf 108858027065412)) (node (lf 51132727140427) (lf 14020088513050675216444) (lf 9298167905236374257692) (lf 990902974870536204))) (node (node (lf 14429905047) (lf 51133398229021) (lf 3195205) (lf 109963645550650)) (node (lf 32438747504683) (lf 13282196226605860044900) (lf 109960826814480) (lf 122610311200776)) (node (lf 68723839311917) (lf 68727597867109) (lf 8265060162915189489688) (lf 1004423676739420234)) (node (lf 999912930287337614) (lf 974959) (lf 13422297128) (lf 5369266196))) (node (node (lf 990895282853224602) (lf 15101305037) (lf 3227987) (lf 1117004865827602496)) (node (lf 1966224) (lf 16846250155) (lf 900805697581842456) (lf 122610311200780)) (node (lf 680003) (lf 16712130743) (lf 109961632088092) (lf 1044957723861254236)) (node (lf 1728595) (lf 8658034801) (lf 1080976068271767592) (lf 1044938474622844988)))) (node (node (node (lf 2885787659) (lf 1761481) (lf 3326221) (lf 1008908577555300396)) (node (lf 2214830097) (lf 12987084341976450695200) (lf 3539313) (lf 1135024767264325718)) (node (lf 4362526745) (lf 16040714415) (lf 1080947480969183256) (lf 1004423674323501094)) (node (lf 99740291233317385855918146) (lf 16980599003) (lf 927827290380304412) (lf 5368872972))) (node (node (lf 10035389081661512728588) (lf 138003542139083) (lf 3162419) (lf 918834384642506806)) (node (lf 417827) (lf 7047274567) (lf 684626310882066448) (lf 127558314950719)) (node (lf 7010609527555859234970) (lf 7852679219) (lf 1008889885857677336) (lf 115455096930372)) (node (lf 51132458688525) (lf 16980598973) (lf 112155286667304) (lf 127550328799244))) (node (node (lf 3959660571) (lf 68725987057693) (lf 3342661) (lf 918844287629230138)) (node (lf 15704998059) (lf 136905372803273) (lf 927851484065415184) (lf 134155384815624)) (node (lf 16980091067) (lf 16712114419) (lf 9298086838244058185752) (lf 115455096930384)) (node (lf 62127843434573) (lf 2105583) (lf 131948912050216) (lf 1098989367538040852))) (node (node (lf 778267) (lf 139103322218653) (lf 3244381) (lf 1117015860944044096)) (node (lf 12550856883) (lf 16980467917) (lf 8264843990133075312664) (lf 134155384815628)) (node (lf 1630279) (lf 16577781943) (lf 981870486713860124) (lf 1099005867393450088)) (node (lf 14698602707) (lf 8657969217) (lf 1008923970718318632) (lf 1044938474622943292))))))
set_option maxRecDepth 524288 in
private def p12767 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x81c124401b81aa117c22b841b0822006c093883a91230abc184488f82da03ca446c2af060d222e1b583909113003402c801a910f007c01748858ab2220e327811f024e19da232c41308c9137e26f869303c21392440c2bf0185128603484a0906b0d44081464585e20c0a250c3af02c505a634181270c89036e0b4816d01b510a619f8043110203ec220843f0852128441a804a9103048c092887f8096212c1ac442388fe0d621a7c0ab08450c3e1a7830e80e3009c04f807090fb102c251487b882e05e21b7c0670756091a107c05306de083a218c26102a610c243cc057043515be128850482bb018c0ae8072895b0fd41ca825510c111162b782510ac904d6141807481af0c7c01c81da80c302bc06b814b073201842568135088a112243bc2f301b9216605784ac84730e6411c44df83ba07ac26f44bd85020e7c0d284bd0486023c10182ff10b2075a212c3fd015a109243ac00b01750bde17b80de840b0814106487383fe0f8c1234871834a21be1ed83df10db0924435c08f08f110c602f8397086201c2434c02f10cf107c22f48658822115a0c3c18703a912f61cf84bc9087028442a844f0916097c4214165815e059224fc0b9080e127a243c47b090d09ee05a840b04f509f605a827d10c9109618680330849217e02f815310cd11361fa815710bd0596200816486970de41f7430f86960fba0b2c44d02c900c6018830f084921560ac885490cf0e5c09a486588160a9a06dc2f301b5218e1fa8861902e0ed4240844890bf02ac014842284ff101c13f44ab815e12aa42ec0550231108e40b8423007d10c61da8431096d08e6030823890b7015408d485983120ad242bc2cb019121561fa881684f709ec153485380ca092228bc2d5032514260478040897b0694124448d816201d2194c48d065112ce05c8277054d12c60d283d180ce0eac124432d896a122c14f4327865a0f4419343ff81420ffa24dc4ad089b113c24582a287ff0ffc40b44238846113a13fc27f093510f640b80e3087a1132256c401102d12ae2008817104a0602254c05f00e1129e1cf8248894702e4153449f84f20a9a246c48d0545126e05a82a6892b0e5c1da448d8916127223ec2c905cd1176209845a88a70c8407b4425807e0ca4212849e85430aec22e41f987e6097c14f41a38a12145a03dc40300f503e605f80f881b302f406c418185160a82061c173030102ee05d80c2818302ec060417582ea068a07ec0bf01f9060e0b98182830b05cc0c2417782ee07e20fec17703f907ee0bb81fa84730a3411c408188a60202228c45308a110962298424885f12342174447891a11f2211c48d0845107e223841e8837111c20d443d893610f223dc4a908f5120625984b0888b12cc222443b896610ea23fc495094511d624a848088e3129c23f446f894e11c221ac4ad08dd00162558004881b12ac23a43d9897a0f62040c435010100162068004826b059c09a420f851e083a108c28f042106860ba81a0833f05d40cf429f85160a7a14ec28b0539210e0578842828305a40a047cb852a1f2a293c1690a4d21461a88204903b05c440e40ef82da03ba121c2950485075e14c81d683ab0a640ea41db8532076a08bc16b022d046e0b5811a828f05a40a3413f82d204fa10dc297043504560b58114823305ac08c424b852a092a123c295048d091614a824484930a5412442a785260a9a40fc16b103d10b616a842c886710cc040484f906205ea252c0450a8511761ac817b08ba1292426c0430a85212e21484a490930b4c1658390908f0bec15a484585aa06520bdc17102f5210e1458401053d124e42184930a1a047c2e544938252124a421c5370c7a048c2eb46478596032a218c4530861172605786468a4b02dc02e414187420502151c28b0545142629285c90a16048428445c9825a049c2e44525825e0494095852490830b2c171454382e2012c418817a8a2f150c28b46478516100414f8825102d050e0b481428ba3020c046805c8a87150c094811f0ba1150e2f081230c8d14ce045809700b9145e2998517023a150a167c2d3059e0fba07dc0bf01f520fe058805c8a4f0e840a144938a4e047429b4483892610662418418828b05a40a2483d85f2037a41dc2b905b520e626e85a5004a18b241bc2b902f5201e0e281c30372201a22ec48308b910a62418428906b04bc1ac483382e2071c037881d104620c622f842b888e10aa417c2d5019505be165839a82cb0fcc0b280af02ae05ba416c43f084d20ae1cd840307dd10fe255843e905300dc0204417882e115a242c039032910b607680c88113022404c8040873b1214259842c87370e741cd82b483b30a6401c81d8904f0bc41834825889e122e246848a875305a41d4831107dd01ee1b383cc80f301e4041807a9047010c02648218252048c31f4417895a105a0bec17102f9207e1c080570231119e23384ab08a9207615d817c90370ccc19783ee9033011402647cb873e091a25dc38b071e0fba25cc2f9035912be08581050f95076618f81d8892f015402e447985320762195c3d9065612e425d849688c312ac233440f881e118221cc4ab0871104e209847889230b6c208c411092110de25584368843126c2104443888612ec257481782ca05ba40ac68b03de1372273c6a303d6139a0efc1e903be1a4a0bcc17102f1) (q (ReplayFast.packedGroup 6 0x76a34ac0b30ac60f2c03a468185a20fba33bc51105c1196e15783048c970bbc18242dd85ba0e6a297c129023a14ba2dbc5b70d01165e1d085968c7b0dec36d435387460d4a13ac39f04e9015e1c080568c4f0b540644121824204963138125025618f2313c64b023a19ba30fc32f0c3d1566313865b0ab219da32dc12b025e14e2329c11b0345156609485588bb3098c2388458837706ec3da4569825615a2100c3310401172e32181230a7d04862eb85ef0242172a2e6c5d70bde04b4286450f8a1e176408f85cc8b2704b42e241418282164a2e0c5830b4305542e14201840202e407a80350081153e2ee858102aa170218ec5d70b7a05542bb42018b42187c3b982ed01ea0c7401a8041016e080415a45498a92153a2c7c58f0d19190623386288b430fa42d08669023603d401a8041016e08bc0d14543808a0aec2a146278a1e17e409685d88c2b04ac09286148c3f0b1417241df83be1a2a30dc6670252151a0eec1dd0d29168607680f48a5704842954193832605f22c9c61b0b4116462c9859b0c46054432b44ff89fe164230dc65b02a2189a2c9c59302aa053430d45938b16052c2c94599824e19022cbc15f02890ca61fe83288b231d2c3a344678c3e16440a58598865307a419441df83be1a8a1b1c4670ca604b4297420186c608d4100870a8b1f078c342449b824204b42944401815e100424d41418282165c0a5858e8ee70f7c1f4862186d20e4230fc155029a18820a0c155029a187a06ec0dd028119a604280950081199633281c1036e1fc2332c7fb036a1fd227fc74b014e028427f45b78b6e053c0ac85968b6f19940a685b68ca7119c32940bb83ca19a2008c0110175110e221885e8ed30bb418144dd89be13722a4c5490a990cb612f832c8d03168432d81530d011d6e12986728cab053c2c945419076092a298c531024215020b4c65502d11d2e05780a3015213d23a3c53f013a168217ac2f501b916ae08281468a4f03fc293808d023112561b685aa8887110c24a454983c61522100c10504010d4e13883528e5b02b40f282a28e3f080c0d282428e2b0bb4182470b87ca0f7c1e682810df51c0e16282e28e030b1417046fb85da0c1a18cc31b06310d4e101850284030f941f4820106ca0d4a1a8c35105691b6e0808118865b0cb424a46bf846a07fc43c427584ea214a254c0270b150e761ce84a887f30fe43074655825a047c32a44a981460544254469187fa0a8a2d5c161079915ae0ff823480af015c08d4567846a081c10d441782220cfc4164219825e15020c9c417003904e610c819281bf04e406f45658032105c0be4563816601ca212c04308890056067801483cf079c21244fd858a13f22afc15507fd156e05088548a7b05c441b452d857205f2288c2c5058e0fba271c6a109c60794348450380ca091a280c08d010a01d227ec2ed056913ee16a839a86330c6415a44f384d2069443884c7854e020c043824907ca11e2246c0b31051119e090811f0ad1111619f80fa873309442ad42eb912a22220e6c2b3060905d621b841480931b8414a8299033a0122069c86502f9024e17980de80930124385802101a61c1c15c81bd02fa115420784610e1e073404981750e020bac38182f981ce21da069c70700921c2415c8299052e211438080d30d8a002c449803d0e1d034e06986c4850f119c0be42378e3e21143a541b185e60c120c2c3fd0651024e00882c30309012638a804900b21b6a024c6fb050e012410487728093082c3bb81b10eb608dc0248093091a0a5438a806f046216aa143c77f052e0a5438a828705f2214439687470086041a17cc77f0e2a0a1c3b98045020e1d1a143c1b10eb606e43b441b1852a0a640cec2f10361025e14a829905f206c2024c0970e2a082c3bf82070ee601143a380490366041e40e8069913e117a024c295012e0a4c08383af050e01a4103820b0e2a1d1c3b9877f057601144278048820f0a5414c839910c21d6c08385670abe06742ad41078e2a025c1e3877f012e081c3a387730576011419e81068733025c140876901360a4c04582990abe15ac0f28041098d0e1e14b829510a10cae129855484b3071c0be41078096212c1ad40978eee0f9c1f083eb052a025c1c88107079a058419582590aca094c28142598eee0f841f580970722041c1f383cd02c20cac0af877f0d7e0a541fc838704b214f4095851084b30a2414c8253049e13ec27984f907320c0412c850086570a4c2b4853f0256144a12cc30d03c60caa083c77705260a54083808b012601d204bc77705260a5404b836d020f13f4083856304be159a083c25304b215aa04bc7770116024c03b809707d60a540b0810702321114296853d02420dac2b2444585260a54222853f0a5e04841b58568888b09442a2853502420dac22248ab812612322b7c0af02ae15ba371c297052a011402186f310a21b8a430c29505320bc40d5456f87ea0e54430452782be149a27ec4fd0ade13fa454c86505b114260418508903301b440c48a7873e090a452c2f30611228e179830686fb0df415a48a185e206b216dc2f9035d0afe15f82da913f10ac0254879870221e244ec2f10611226e21f80fa905b010c025882d01f5030621b80c0913301642a140158016016400a489785660c22447c089111d225620b817a912705ec20b80189077) (ReplayFast.packedGroup 6 0x87422e84a309e6020c03e845881070a3c11484e080fb0a9c04180b503e6009c023807d07a60a3c11482090f960dbc34f84310cc107ce14782290b51075e25b8451102d063618a8479078e072444e40998132025414483ef03ae063411e41d7843609040ea41af88f20c543b441ad863606340ed41a1811e0744125418385e206ba061c243048a0f94435404783e6060c148828f0516030c0d080470d5e1ac40ff826f114d011e0f9828f0516011c11f826a808f088c1108183043e068412c81a103e615ac0618183008e0a2414583df07ca0fb418a82430cee09b413782630d5906860f981fc818707cc146828b0186087c35081f30186087c148828b0d26060c06182590306030c1d783e5062a07fc121826d0ed1030e0f98183008e030c148828d051e0a2c35986af04d608bc35b835703420f9418c8203035a092c04781d683430a3c14581f304d60a44357828d0d66060c02380c308f207540478189035a0684101824905de0ad2135c28f05161a6c0f9c22903e5098e3ac81b50e89068602380c3032e06b40d0874483e70874131826703e5098e10e828d051e1a640c1826310de131a131c21d05220a3c347425983aa11e4109818d011e092c11ec3a3074e0ad211dc31508f1060e11e821d047a08ec1458183043e1a2a0c1c18303820714372418383061d040e186f4847b0a2c147823d0d360a2c147823d047f08c411785610d6e0a3c145812d0cf908f614782290cd608ac116869d025a152a11dc227034a0a3c11d829105161abc1148291051e08ec11381a50d1d08ee10f8227043a0a2c0d282910d25089e22e821d03f9085615d825883fb117410f8226830f00dc0ed4183851a0a3c1458187030607f413b86b283fb0a44147828b04d206943574183830e011c061828f051607f410a823b0306209c16f826704621adc2ff812f0ac1060e3b881ad0e9a0a4414786d9001a05dc2328182835b065c3a281ad0ee108560c3845c83fb061c147828b03fa099c34d41fd830e07ce146828f0d31061e1788187035e07f40238291051e0a2c0d987450dca08f40cb87370d9600f400681f3042a060a11ec187051a0a2c10e86a0844f0a3414586a0839f0fa40e7821a83fb081c061818703920a3414581ad0de2070c10e86a883e3070c0be4187843a030c0c38227035b0aec11e4187843e088411181ad047e08ec17880470ee2061c0f882e10e020b240fe41f18d7a0ccc0f841ad85e209b40d6422784da0a44145821d043e1a4c13782f1044e0c0a0c3c2c7030d089e11f821d0d76011c3a2821f0442088c178831503e20f7423e81fd8d46159a0f8c315051214441f7818786f20ad2023c047030e072c0d980c303e21b9439c826b08d6104c0bb82070e7d07c60238187039606cc06182b702fa11542068177054a067c0fe4187808e061c06182b7036605f422b84350392089c0d982910516030c15b817d08ae10d40f8832108b611d4178828d04ea098a0c3c047039206cc146828b0dca1d04365818708e611d4234826484eb0ebc18242278dea1b540c3c2910516061a112c2f1056908562378462830f00f40f94047830e011a0cfc28704d5061e0c381c3038206d40cf41fd840e1d520cfc6e90dea0bc40cf830883eb0cc41f7419f84de06ba0c3c0c305220a3c145822503ea07f40f981f100760c8418386fb05d20bc410a819f004a20e42d881870b650856146828b04fe09d4354419f856e0a4414686e9050e067a0fec2b7044d07d606182b705220a2c1858321086d011e37286bb051a0a2414781f508da11cc2078461081a11d410a87370d9600f40fe81b9038a1ce43a082f1060e0c241988337077a0fbc1688047056907f635d8289051e0894135873905e20c1c18481fd0e5e038439182db097218d443b80f109d507f61d7828d05160f2c131874083eb07d401e86ca83eb0a4414581f503e60c840dc830705e21ce2023c33b061e0d24393873f008e07f231ac30706120c54202839f07de137e1bc837c844b0a3c14586350c5a089431b446980de1c1222ec28d051e0a2c34c82290d651166147828b0d0e08a43534437844e07c2152c2070de109ae148828d08d10686148828d04761d640da817d08aa11840d080210df108f60bd845d02ed089e22c817c82ef0cf4146828f02ed030e06184370e91030e0618748842b0a44147888081870854148828f0516089c0be82a905721df40cb874f0dba030c37e8463007a11bc0f9422785220a2c22b843503e600ec22981f0842b1c64146828b042a1de40bc845b08ea099403786fc842b1c6426f877505220a2c113845508ae118421a81f106421b041468289051e0a2c34286890d161a1c11e826b054a08543b483ee8d0b0a4414681c90eba1bf4234c0210341089e38c84df0eea1b04148828d051605f415582b90efa089c0e4875d0dfa067c234843503e600f436e4227851a0a24147828b0d121a2c343823d054a089c10a881b0ced137e0bc845d03f5121e037826483f70a34147804503f510de0e186fc80370b040058455003610dc43a42118d22121c108418187fa060226ec4dd09be1a2c0f28684895305ac1bb83ee869b00a425442f785aa064209dc13b05ed0d261a6834907dd11662378458868b0d1c1a283ee8e3f0e8c38f474b81561d1e0ab88168e170dcc1b882b48db705fc06b46a3812a))) (q (ReplayFast.packedGroup 6 0x840ce41af804206ba14ac0210975040e01081028357008433b417980420d22061c0210689028601084a881370084288409780420c3a045c021059d01fe010882a809f00841d4404980420fba022c2bb109900860d5809700420f841f58299040e012403f8391045e022c0678045009e1c82022c385008a1c1c388833d0541011606783eb07c20e441c280450e3a013e42480c2808b0aec05080450e521bcc027810500da1cc2045c07f045e0124299850c80ff06ac04b8021040e0124299807f0532026c045804102f200f425f84c5025613020bcc6e10dce1bfc371829480ff1c3c3b687610a861cf2024c0970042081c14c81ab00b205e402487070e2201fc15d833d0e120034150812f11261c3c01e86e085331b0c04b80210d8a081c36986cd03561b7c0bd86d108be070c215810710321b1c08286c8852b0aec44c41ab812e082c010417982f21c6a083c81d08aa10fc021810682f3016436f4107867e109415d881d020e116c0938422812f06ac12682950532025a034c06902f10a5e16582e485270cd41714181807a060203fc2970532065c03f4291852216ba05ac3350169006e00d852c807f1224210803e83570a9c0d5822f055506ae0d582930d150aae14982a7035619d43558231025a155a153c2ab052a06ac15382df05861d6c2ce42df865613e2161c1ab052a04a42f982530af10aae15381ab052a0b0c15582df02520b72161c24d07ce0f8424a42a785860a9a16fc67304a219e216ec5fb04a217ca161c24d11550a9e16181ab054d0b0e0d58253052a08c434442ab87321552153c2310b490a96159830683570aac14c8295054e06ac15242a7854e0aae0db81bf0ddd0a9e17882a58ea6071437542918caa166a0fac33703e90a3e17e82b485130bfc385428786be0ad2022c05900890a160a5840084e302c42e8807280ef0554255406584e2019403b42838c4e076417b427587d20f7c1c8426f859a1a020d2c283034a072a11fc0a3047d067e0de819e8037033c00d4023815e008a136c0470e1909ae023873a84c7011c3b34259808e1d8a125c0470dd9091e0238750848b011c3af4241808e1daa11fc3f3065900de01b847880630ff40184077816201da11bc32307b1089e1dc83cf076d088e16e881a84430a140f7c16100f1028615d8428813f028c050809f09b505ee15d817a806302b40f78030843b0ddc08d421b87e60a7a10cc3e30799075e0f181d683fb101c25141f387e61d2c412872c827f018c09f40bd81fe045c08a83e3017900461618010807f02b401f41d7861a06120e9c31503a9073e07f804a835f0f0c1de83ee835b078c2f341a1880618820cec2ed05de0fba0bec6650ffa1fcc0e387a681b30d7415a402f85a20dd40ca401f803e00bc20e841f0872117c06c82ab02f9063601b823a809f213c02740138b7a135c009851c82e30d3426b4143852e0d2a081c30f0205011619e804510fd03ae07580c8817f05a42b640bd811a050a05ac65b05c500b60e1817d10ce00b204bc19d039502460958218810715b40948682809b0abc171404b86ee0462011c0a70156130a010c7650e86024437b86d7007a025c22f842b083e008438980830096008c02640978e8605e4048c76503861bda002c0bd003e0012025c1710106025c3bd82bb0122207422a845f08b610fc215847f009601341ac806d0e6a041439581270889025e041810902161cac39a80bf00da01342138005016a1b5a010c02f110e008439280970ead0606434817c81870cd417240b5852e0a64005800d046d026619a830481070114021808281230cfc19e80838e560e1c3b7407d83d20602023c07d008e0a44147821d04521a3a03fc2c9031d01f6145804705221a4c145804705220a3c10f86ae80e3075c1d84047808e01c4113807f07be0f6c104820b00fa0dbc12385030352023c1e08083035a0ad2041c28b010616dc14785b503e61ae2041c22709e601c4203840b04ce086c437407f86ca011a03ec1d5034211e2038c08300fa01fc146828b0d42087c038407f80e201fc0ff80c280ff01c403f808f03a621cc04c407f80e2011c0d6807f068e089203fc071051207fc123808d0122073c1f7821703b501c603e8047051a0a3c14586b300e201fc35c8361073e0c6443681a9056a07f4145828f00fa011c03f86b9051a1acc038839f011e0824123407f80e201f4145828f051a1acc03f86b5031a06bc38f81a5063221ac05a41af80fa0a3c145807f0d6a0ebc35381ed09da00dc0d7807d05160a3c03f83af051a1acc10dc1a906050636146828b051e1acc18d818d034a1a9c0f6869b09da06240c3418d851a0a2c14786b3031a011a03fc3af00e201f4145828f051a1acc03f85b506a6019405a821b026a224210dc31505160a3c04381fd83b6062434d40b5847a0ad40d4824880ff01c403e828b051e01fc05a81f389420a3c145828d0d66011c39982610d4e06940c6c209018502d6145828f008e01f414686b3075e0d9403883d1096206a444882b480e301f4145828f051a1acc13782710d7216d4038807f82b618e2038c04700fa0a2c147828d0d6609bc13880b50b6a09b435386b9049a0d541ea807f07a60ecc25a842f00e213b401b818c816b01f4147828b051a1acc13686a704de1ad40f684ed006e19140d7407d80fa020e105804680fb) (q (ReplayFast.packedGroup 6 0xdfc08d42f5809200841c14069800601a216fc0f301ee00d4077412382462112026c04d060d05fe0bf821084eb03a417a41d585e206fe18c8036834f09d418240f586320752079c0f501e5050e41e81d8812f025c0a181a7037d06ee017830a81eb00bc07a41b5838606d20d3c1c7037506260c481a705690aa623382a90c8106760ce830a859f100c1c841bf8f5a06fc4024205901a081440942af81420cfa153c403054d0346068862282d705ac1a942ab8252047429a4205837a1efa063c0c70191024628f81290b85020e0418515040a177a041c091010509d615782e484d3186c2f242038b1e1a2a05fc203017d090e0ac865681e303c4287423f8342196a112c2250395088e18c81da840b04b430741f9838a17320cec3c1033a0c1a0dbc35903170804174415d805e0aaa0a7c0a303f1048e0ec862681e32084078411f8246047a0a1c09710221ef40de880a812f06dc04b412b825604a42ae4123874a04a4097867e823f1774305812d0a2503fe1b182ce81e314e408e852881bb10241c840c982461512063c3450a31030e0a68662812f025c4038364816f050c024408b82a608fa031c18b0a3500be01780f10186052406385bb0116018c05b85c700aa0322031c02f018e018c28340c98ae205342dc82fb0191018e01780c70b76018c2e3808b02d604b42e282d706ee088a031c02f018e16ec061814902b2053c2b885b90166018c03940b7816e05640a7857102ba16e202ac055107d032607f80dc818f047c06380b7019106361bb888a8317148c0ac84f081a318cc0ac858a8187030c01785bd018600bc06882310a0d034601780c30b76164c01780c3045e16f2061c0c3016e047c064c02f092e0322061c335031603c406180d0818f00bc063811f845e08cc068c02f0c4604a428e40c38186189c0cc40c381860354068878881931854315811d0c31031e063862b02521482063c12b025e146a045c08b078e00bc3118617023e1472045c23103460cd4204808b018e0e8c05040c7846608bc249408b86220c4c143827480c3223c045402f81e221dc284802f018e1a542cb8591018e0bec0178061061e1c2c0904061831614240788877018e165c180802f01120cdc19881f504860e7c43e818300c1031e0178509018e05241e940c7805e02243348337066a03c40c686270192031c15782b11122022c292837d021203fc15383ad0d7e09a443e418d805e19a419b818d0a4a0814259823500ae068a102c6690a4a063401781a300ae08d443e83b7038b0ea429b812b0aa1063601786690a4a07120c5c66901e2062c06480c705a60e5a0c5c6690a4a062c08281150345062e3348525021600bc0788337066a0d740e240979016201c3d7402f866a06640448337066200bc18080970562062c168802104860eec1cf8204812f00bc0c68089066e0cc404b884681871e4406787e6805f0cd407881990c4e00bc11782d10cd21494329402f805e0bf40c68089066e0cc415a80978186025c086402f81e20cd40cc862711220c2401782f100ae0eca0c6c3350332022419b8331031a0f2c1df80210636211a0c6c66901e20cd40cc8627020a0454292810b066e00bc17e82a7034500be19a819901120cdc448889706120bc40ce818d005e0b7a1e9c563018102e605c804082fb093c12e857e80c305f403043b984b60ee21e8c5f102ae175a1d5c3ab0a8106d60da87b885af0bec38581a08247178c0918648826b02cc284813481a70ae406982d6879f144c2ee811f0b9d071610e8492838320a40ca41b7838a06dc0e087aa878f19a429242578c02095c2c043b984c216021dbc50d0bca175c2f880a7095a099c2f443b5896608d21d9c18d0329051e0b180ff028d0ec60ab843c875304bc094866e800b20cc002401790f6005a1d3c0ff02290e962b4853e87470dac0b443998c1a10042f14397820a04621c3c3bf05de0c22030c6890c761a2c33380610cbd010e4428043093614e2021c04311050df6187811886f30c3c42e432d8b56058a18dc0c3063506ae170865b078a0efc0d5404f809e0cb21bac389101d0d960da87b686bf0674182435d90920e441bb80cc86b720d4106435985fe0c3a1abc2fb080a0efc1a9c30f00910d36100816286970ddc0d04349880602821a2c11f0ba50cfe04580ca867b0124045830f01950cce177832d874a0ad20a1c14306f90cae128856e859f190c167867e864702a4260431b82f20832021c043024e18fa187c37f06f60ad2181c21710890bb617982b485d30efc1e2804885bf085c1c142cf824e14fa161c15b0a890176043809500b90aae10087148553168c0a8865c816302c403942a78e160e4214cc02b0052132a121c19d035e0c2211ec1ad0609044e44780970226067415a416987c60f6c1c840c1818205a42cd40c182ae05542d7400b801600642b28415055203020d6c70b00fd05ce1e080c282d3056c33840fd857222a40f8406b80d6135a05fc23d048502ee0b48531017d027633d811f0ca101ae31781e50c61014605d84d88087047c096864e801f17b426785eb030e06b2002c2bb067e05cc021881d008a0a6422a845b013a0a84035843f08fe109407e835b00a20e5c1f883b508861204002800f086506060e181808533208c418817a84df05bc3254021804209ba0fac02103e9088e0108222833b) (ReplayFast.packedGroup 6 0xaba0afc88f0339052e44782e88263223c0c54103911e06aa080c88f067d03ee44781ac81cb223c11e4021911e008206cc88f03e9026e44781ae80ff223c04d405f911e01fa024c88f0091013e447833c807b223c14a401b87c6013a00cc131005e1372005c1890405000e3c1879d00161f4c3e682b90fa200f40f881c308aa117c21f841b01aa006c2b280190f86000c3e7882f05aa043c02f82f1056a0cec08080fb0f91017e02f828280171f443ce87cd03861e0c01e888f0f061f3419a8009020603cc072800b0f8609bc07680d882070cd406787c30c8e09bc420834901da215a015c171078e13dc2a3802b0a3903f61c4800c813b027414c855c81e300bc1e3851481d3040c07940e781ae03ca06dc7ad00da1fca05fc4cf03c2179a006c00d029502d60ae82de814b0ac405f4023814a0a6c0114093805e024a031c18d00c501f6051825d00560e7403e402786260aa401384cc8127024c05a80f302da03a40d883a101b60bcc14a82a681b70f1c079866901ce0e9c0d140d9852a2102064c279046902de26f870b046902d617980b50132036c1dd83c10136036414940b584ea06c41b383c10776228c06d83c705e605cc02480b705da0b440cc83b480b715641a580f0808f0a9441384fd006d00b61cd80b6800f0f1c0d140018f421e1c3ec80fd0e2e06f43f1803d00021f9400f87d5000e1f1c17c88770f8a0394067800a803f00241e283bf02c2057c07b834d052a0482004c0c90169001e07082a3003d00060de87d90f0e14b422b841108be106c22a843f05721f8c01e80d5003615940c980190f8a00040018009000e016c3ee82f9030200b441787c7021e0384023816e837b1f6407e81b3037a0c1c17887de81fb1e1c07e833501aa1f9207ec7a1066a1f9419087e3046e1f1416080fd0fb108de3c387e3007a0cd43f2802f06420be418884cd0f8e1f640cc80e1057207c407e81c30aca20bc3ea8455055a000c087889b095d05be25787d4819b018406641418f021e4c0de8796826f023c043807480af207c0898056822f211408b411b81ee03cc18b80ee822b045430682550be9045612782dc81930e3c1c5835e810303e403c822f027a00bc08a82a5078e068c114852702aa0f1c27f802f0106047c0eb855903d205040648080822b0a040e580f9009a0bc408d81150419046e1788669045e0f1c08d81a2822b0d4416a819881030f1c0408401023d02061e3802f0102142a044c201022a0224174804d033220bc181837b06b2055208ac0890cd2087c026822f078a0efc07c802f03320b7c1068179022a04dc428883d0491059e3ff83891001013602683dd0806048e33483c7005e2104329404d809a022407c81cb024600bc11781210e060e8441e82de824705bc447802f045e048207cc0f905020136017804c81f3066401780f902460a0410f884502ab00bc0aa4123850200bc10088a305bd03e60e68281054902062ef85dd0bb602a40eb405f843e048a023c04701f603e415683410686059c02f82d901020c9411b4019801a0062034c377059d005e01e8069002d0bd603982a885c310141dd82fb065e05cc18d42bf878e03da154c58b055208c427842a98ae204a42c4425784ae0ff41fc42578c120fdc305404d845e01320eac1ad05c1052e00c8483057d0506154814103ae052a0aac1d5060d053632d81b1028901ce059850900e5052e0a681550b2a052c2cf415582a2055432c414384ae1612081c14302050536312858d029a1872171c35b02190a8e07280f2815b010401a80f28047008c05640a580460a8c05284da8547008c056853e853b076407940ad815a0c8a102c88f016d05e60bc82f4825704ac10242998a5614ea148c3b90b0e0974306424382260de20dac52f0b9504ae0da812a813b090c04e428f87ea1d1a12fc0a90651095e30282530c15025613a8094848704b42cc4127824e13ba013c0270b7d025604a8048828b0ccc0a2421986ea2032101c31908f107b610f857c83bf028c15141dd8c26182c12f858482a7086427381ed03d2139201fc03f0539022e04586708263077c10181e903b9022e336808b0b35030e14880c3048604c40a982908467087c4224219902a1a320dcc17d04ad04f61ee82188117022c32b412f905e10b40b5412b901206e43d8412181360b8a061c0c30ce1040e06b882f00710326095867b025e032204ac13d0205017602e823301290176147805d012a0bec14c812080cf019c1d543458b5a07942d3405d868a0cc404a80f3114a01721a2c09505fa0a64147812085870d142de41f38bae17c42f584cf0b7a07cc2f34299861e216a02ec05d01dd0a3e118809482e305c441c418d831a0d4c27a418d82aa0b0a068c3d10b79030606080d082e30a640b8410787220dc41b9828e812b0cd404a8409031a041c249407187ea01c21aec69709d20794352435382ae1412189c3130af200942684107845e025205ec1070f19025604a81f880a301443364095866a066419880bd0129049e2c281270ae90aae1b082b4819304ac29d40c781920aac0634345899e00942bb40b9806a02e218fc03308990c6e04d82b482370c3c08d4313805600a4264413b83660c2a01cc31f007102f619b833101260bcc0d180bd027605aa04ac0f3034602540774311807a133a01cc03901dd025602b8095090a)))) (q (q (ReplayFast.packedGroup 6 0x22418a805d09f6013a044c05d060613ec06c4085813201aa03ac01b066a041c0fc401b80ba0cd40cc833706620bf418082d5025e20bc15a80eb0036044c08b863d068e08ec0468085039201d40b1810c810f0314121408180c21f0203ec63f0802193203dc78501aa1f8203cc0d50f0101b63f680d50f15012e3c780d50ffd005616382c50296196a006c7d700fa1fbc03d803b00f2042c407800d0fd204442128441083200543c9400d80fa01ec0368669001a21040258646801b01ec334879300f2042c407807d0076203410c80d5056e01dc006804b105e200a03ec10500f101ee03680f680f31eb43f9806d0fae03dc06d82f5012603843f5406d8f5a01e4030810b101a1e4c02e87f302121f5c06a82f900da1fbc3f5813301c216e409f82a880f30cd41988337101a08643c9805d01aa046c03b406f8332133a032c647012a03ba008c01102ea2222030c38d00de0452026c5bd0bca175c26785f10bce02fc18f404381ee177c02182290bd9010e02185830c1201344218610809b18240218583078e17042e4802704a617dc3018083073e013403d8367080608bc144807d07210136021858301e2029c126804d0c1216842e4404d84ee09e413385f70c22180c0ac84ac808704d4110830a80170acc17880f4801300240cc8093005e002c16a82cd05bd002e02185090cd2024c00580f905fe02240a282ab01020df417140398c960cb2005c02f039a010c0048199043e070404380f30072002c4224039812600e40ca4043808600bc0048199111a0a940af8827037e085c0ca4043805e0c2c11780f903fa0a941e380610cd2014c03c808109fe04640aa804280130134017800880c314240444007893e0f1c003823480a700f409e40078702001a023c339071e2102018c629057e0242005c00b0445009e0138031049a07ba018c03104b6011c029822f0bd5014e018825b008e17ac018825b008e08c408f4047808e03dc13d8026806300c40238027036603fc26a860d03d6114c30880530a32178c0968335018e037403b405380ca05241cc4047805e04ea013c027052208a402382610aed011e0138291006308a42f840278062009c023824d0372014c1cf81b301ee1014030836d07990186202839f05f603a405284a701e60cc415a808f01be01840774053878e144c01786090bba153c1ff844b08f60db410080a100ee014c10640a1873e100c050816880a707dc0ff820f0bfd011e11485d7045a1434115812d00ed00c60138581045215da013c25d02fa02ac1cf80270aee0bec06c822f061e049a013c4ef0366160c0f480270aee07b42bb85830152014c0b08047030a06641eb817e804f160c0f484ef015206cc2648577004e079c018857b0ae6087c2be805304be0f5c09c40ab84ba08c42bb40a38156139200dc3db003500060858000805b0bfc01640898792022203ec1030c3e069c1c5814a80ef05ec05781570b8a01f414d80770c1e02bc2c280a302a2093412e81430bf212c40eb85fc82a30a6c03b82570c1e02bc2c280a302a2123c14f415188a2157c2f0407d8baa01dc30780af0b0a17140a8807d0bf1054605785850baa17140a880770c1e0a042f08859089e111c2f78165097a17f40f1828482cb02bc14d8605028608e40cd81ca80ef00bc26980af0b0a171418085f903d6097403b85e0815f063c307802f09a605940f585f90302063c307802f09a605940f285fd03d617e42f080af0b8a0a3c22781a509161814128821a82cb17840b285c4831f0c8407b85e10b8a063c0b2c22102ca184a0c7c02f0c1e078c24685fc82f705ec30541818602184a0bdc2290bdd055e2f782290b0a1784309860b03ba05642e441538a8e08bc2ac40dd86ee0dac06e404988060a2402441078812041a074c2f1061203a41834115866a0022064c15303a61372033c21310a20d4441a818f0352019a05dc2c9022902761c4817a813709fc2f5403d850200f407c8069878e124a01ec09d01360ef41e180f9007a0f1c01780690702032204ec02f0df500f601786fb0079010e05d8043061a0272034c30b06ee057c03441398db6084208ac197027101fe280883e807b00f403f82e681ff04542f981570c0d010e02180ff065202ea0bbc30b0cb60734112401f866a007a0b7c387020103a619b80e882db0ae40064117903e0654168811682d306d41e7416183ae15ea0abc25b0c0104861a284ca80df0eec1e08181024100160378004823705a40b040e9866203a407388a081d300bc0b6882f1142074407482db023503a61e583bf05e2052c385820502da05bc450836f01d102660ab805080df09b403780990412091204cc06f041607ec23b847104960a34145819d090e0962037c06f0482092c123826b0576067a037c241049609ac04c826300de0ebc0d0825902ee116c29e406f85e201bc12c81c9061105de2098177040e0912037c28d051608540e3845b08ea0994037826c81330bc404c82f1075e068412c81c9066a0c1a0d0c28d051608540e385d882f70aec0bd82a108ae0ab4248419d849609640e3826a83270a240d040b5805e024c05a418d85a608fa0c5c553025219c20c4c0b3015900b6447802c8013223c004401f911e007a0c0c88f05c105e644781d482e7223c0db416f911e05e20b6c88f06ad025644780948243223c0904161911e) (q (ReplayFast.packedGroup 5 0xbc0a48227049a05da00ec01d03120094015816300120f1c0e28023092500ae0128115004a00740c483c700c6012a012c025004e002e0148009001500a61b48053059d009e079803500c2014c3348201021a048c201805f00ca0b2c10e4025803e0f1c0128153003a00240c981c4804b06cc0c48011001200aa00ec00d0076009444a801c804b0024034800d004a00242de4025804a1e3c049878b01c20042012c02f004a06cc004830b02620ddc0054025821604143cd80bd0f09005e01780310086005c004809302ba0b7c28480ad00220a5c059818d00da039406580e105de0d2c0a3804a804719a40e74017805e0f1c04140038f221fdc3ff80030f5201640e180168037004c07b401180360044014401b80361f0400887bf013a1eb200dc7ad00221efc15c801b0f3e129410487ba8023004442b801100c21f043d6879f0596006c0768647008e011408987a4802302043d1879f0046043c3c080110f660b2405d8197043a0b9a011c7a30f021eb400d879f082e1e9406780230f7600943d982c9032e019a012c2bb05d5008e3cf87ad0576006c2524011819e004200dc78100b21e7a005c1f9078e002c07b4013866a002c00d81988017002c011801b060203cc06b8013045a00940c585f0804b0c0400d80f301ae004c11680250b3613dc0948576804b08b401380250bad009e1168301018200bc2ad84490876009416180e30b79009611581c48027004c017812100d60d74028809f07ea156c227848b029e139401283b08047002c013800b04fa00bc009801b00fe0cc4019830106ba0bf405b80d90726008c028805700e20d5403a4033826e076a013c27d0602004c00d802f049a072413981d309c601ac1ae805100ae0cac1ca80a310c5002e005822d001608ac0fc400b8036004c00c800b11220c540ed80eb00b9002e009801b003200bc0648183080a017400d80d700160c541cf816b0199004e009801b01cd004e19a801b03320cdc02e802f004e0be40368029002622840b88033007e09a406a8140807f174402a816f016100ce014812b0c5a199c30d80e1023a08b402a807c805301e43df4013803601740cc8301066e0cc417e81b3001a00a417c806d005e0c841c2811b050e042c15e804b01a60304070879904e2004a014c0f305fa0cc419b81f9010e0492013c01b033200bc0378027060200a4161827d03e500a62f380330be203442eb83f5069d009e2f380330b7a00bc2f28027005201342eb82d700ee0fec1a7803f01360c7200dc01b009d015e042835c809f017411982f68037006c18a833700ba0b5428b8057105d006e027801b113a0a72027c40505f6) (ReplayFast.packedGroup 3 0x4185800300020f1c017805b060e00f417880968007000c00f8026800706ec000c00b0366003401780090cb6073418282f1037e0b94001814902160044082819100021b3c3ca87850f3600143c64001802e003401d805900f600043f087db057603f2001c02f0016196c00482e5039a0c1417881bf001a00ec2848563039606440a6820b0186000c025878f02ce05b43fc400b805e002c100800905fe05e400a80268017002c1e3800902e6124a00bc00d002e0f1c00e82b905760c9c004849d0932122c2408023044200f427b81fd0a9a0ff40ef4023878e002428e802f0cb6154c1728023000601cc0ad84f68047))) (q (ReplayFast.packedGroup 2 0x8d2000c03d03fa0f141df800900020f1c00c82ff02ba08140248234800702d405680b30006142401782f9001200e41e28131077e04041bb8006800703cc0048035008202cc05c8509078e00bc049815d05be07e40ae809300020f1c017803b031a00a40a280e501160bc414181d9001e04a42a44001805e) (q (ReplayFast.packedGroup 1 0x45401380f68003001401780010c96024c284832c800b00bc000813506150006000803d03fa0f141df8009078e05740c3803700420bc407480fb005a) (ReplayFast.packedGroup 0 0xd8001000a000c00d40058026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12767 : (runProg 6 (evenMask 217) (s12767,get4 s12767 0) p12767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h36 h70 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s12767 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7717 u104 104),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u106 Z2112 106),(R u63 Z3274 63),(R Z5303 u84 84)⟩,⟨(R u15 Z741 15),(R u106 Z2391 106),Z3746,(R Z5749 u96 96)⟩,⟨(R u90 Z1265 90),(R u118 Z2793 118),Z4918,(R Z6108 u74 74)⟩,⟨(R Z1786 u36 36),(R u127 Z3063 127),(R Z5069 u84 84),(R (R (R Z6724 u68 68) u70 70) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),(R u108 (R u106 Z2271 106) 108),Z3395,(R Z5360 u86 86)⟩,⟨(R u15 Z761 15),Z2478,Z3842,(R Z5779 u36 36)⟩,⟨(R u28 Z1401 28),Z2859,(R Z4950 u86 86),Z6292⟩,⟨Z1893,(R u127 Z3154 127),(R Z5144 u96 96),(R (R Z6900 u70 70) u74 74)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z2338,Z3560,(R Z5600 u96 96)⟩,⟨Z940,(R u49 Z2598 49),(R Z4740 u96 96),Z5951⟩,⟨Z1495,(R u49 Z2927 49),(R Z5009 u96 96),(R Z6555 u98 98)⟩,⟨Z1935,(R u118 Z3214 118),(R (R Z5204 u84 84) u86 86),(R (R Z7021 u70 70) u104 104)⟩⟩,⟨⟨(R u15 Z634 15),Z2368,Z3642,(R Z5666 u36 36)⟩,⟨Z1084,(R Z2694 u114 114),(R Z4862 u36 36),(R (R Z6032 u70 70) u74 74)⟩,⟨(R u90 Z1545 90),(R u106 Z2997 106),Z5043,(R Z6632 u104 104)⟩,⟨Z2034,(R u127 Z3251 127),(R (R Z5266 u84 84) u96 96),(R (R Z7155 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z7745 u98 98),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u108 (R u106 Z2165 106) 108),(R u127 Z3295 127),(R Z5307 u84 84)⟩,⟨(R u79 Z745 79),Z2401,Z3761,(R Z5756 u36 36)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u118 (R (R Z2804 u86 86) u114 114) 118),(R Z4924 u84 84),(R Z6136 u74 74)⟩,⟨Z1797,(R u28 Z3086 28),(R (R Z5077 u86 86) u96 96),(R Z6768 u68 68)⟩⟩,⟨⟨Z263,(R u108 (R u106 Z2279 106) 108),Z3418,(R (R Z5370 u86 86) u96 96)⟩,⟨(R u15 Z765 15),(R u49 Z2509 49),Z3861,Z5807⟩,⟨(R u28 Z1411 28),(R (R Z2883 u24 24) u54 54),Z4982,Z6428⟩,⟨Z1911,(R u127 Z3165 127),(R Z5151 u36 36),(R Z6989 u70 70)⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),Z2345,Z3615,(R Z5607 u96 96)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u113 Z2623 113),(R Z4751 u84 84),(R Z5988 u68 68)⟩,⟨Z1500,(R u113 Z2952 113),(R Z5013 u36 36),(R Z6567 u98 98)⟩,⟨(R u118 Z1958 118),(R u118 Z3221 118),(R (R Z5236 u84 84) u96 96),(R Z7096 u74 74)⟩⟩,⟨⟨Z671,Z2376,Z3663,(R (R Z5709 u36 36) u96 96)⟩,⟨(R u88 Z1159 88),Z2700,(R Z4867 u36 36),(R Z6071 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u90 Z3004 90),Z5052,(R Z6644 u104 104)⟩,⟨Z2044,(R u127 Z3257 127),(R (R Z5272 u36 36) u84 84),(R (R Z7355 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z7799 u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z2214 u44 44),Z3320,(R Z5311 u84 84)⟩,⟨(R u79 Z749 79),(R u63 (R u15 Z2421 15) 63),Z3794,(R Z5763 u36 36)⟩,⟨(R u28 Z1343 28),(R u127 Z2834 127),(R Z4932 u84 84),(R Z6148 u74 74)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z3119 u92 92),(R Z5085 u86 86),(R Z6836 u68 68)⟩⟩,⟨⟨(R u15 Z308 15),(R u108 (R u106 Z2283 106) 108),Z3458,(R (R Z5378 u36 36) u86 86)⟩,⟨(R u79 Z785 79),(R u113 Z2531 113),Z3874,Z5834⟩,⟨Z1447,(R u118 (R u88 Z2889 88) 118),Z4988,Z6512⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z3199 u54 54),Z5157,(R (R Z6998 u70 70) u98 98)⟩⟩,⟨⟨(R u15 Z518 15),Z2351,Z3619,Z5630⟩,⟨(R u28 Z979 28),(R u113 Z2634 113),(R Z4775 u84 84),(R (R Z6004 u68 68) u104 104)⟩,⟨Z1508,(R u113 Z2958 113),(R Z5019 u36 36),(R Z6603 u104 104)⟩,⟨Z2016,(R u63 Z3234 63),(R Z5245 u84 84),(R (R Z7121 u74 74) u104 104)⟩⟩,⟨⟨Z695,(R u106 Z2381 106),Z3691,(R (R Z5716 u36 36) u96 96)⟩,⟨(R u88 Z1218 88),(R u118 (R u113 Z2732 113) 118),(R Z4905 u86 86),(R Z6079 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u127 Z3045 127),(R (R Z5057 u84 84) u86 86),Z6663⟩,⟨(R Z2051 u36 36),(R u63 Z3265 63),(R (R Z5276 u36 36) u84 84),(R Z7689 u98 98)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u36 36),(R u108 Z2224 108),Z3357,(R Z5350 u86 86)⟩,⟨(R u79 Z754 79),(R u127 (R u79 Z2447 79) 127),Z3827,(R Z5774 u36 36)⟩,⟨(R Z1390 u92 92),(R u127 Z2846 127),(R Z4936 u84 84),(R Z6167 u74 74)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R u63 Z3140 63),Z5135,(R (R Z6866 u68 68) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z2319,Z3517,(R Z5404 u86 86)⟩,⟨(R u79 Z793 79),(R u49 Z2544 49),Z3880,Z5859⟩,⟨Z1481,(R u88 Z2903 88),(R Z5003 u96 96),(R Z6539 u98 98)⟩,⟨Z1928,(R Z3203 u54 54),(R (R Z5196 u84 84) u86 86),(R Z7013 u70 70)⟩⟩,⟨⟨(R u28 Z579 28),Z2358,Z3635,(R Z5655 u96 96)⟩,⟨Z1046,(R Z2670 u36 36),(R (R Z4849 u36 36) u96 96),(R Z6019 u68 68)⟩,⟨Z1516,(R (R Z2989 u26 26) u42 42),Z5027,Z6619⟩,⟨(R Z2027 u104 104),(R u63 Z3247 63),(R (R Z5259 u84 84) u96 96),(R (R Z7136 u74 74) u98 98)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R u106 Z2386 106),Z3703,(R Z5724 u96 96)⟩,⟨(R Z1256 u26 26),(R u113 Z2745 113),Z4912,(R Z6091 u70 70)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u42 42),(R u127 Z3056 127),(R Z5064 u84 84),Z6699⟩,⟨(R Z2104 u42 42),(R u63 Z3270 63),(R Z5283 u84 84),(R Z7698 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7734 u98 98) u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u106 Z2115 106),(R u127 Z3291 127),(R Z5304 u84 84)⟩,⟨(R u79 Z742 79),(R u106 Z2392 106),Z3756,(R Z5750 u96 96)⟩,⟨(R (R Z1287 u73 73) u81 81),(R u118 (R Z2800 u114 114) 118),Z4919,(R Z6112 u74 74)⟩,⟨(R Z1787 u36 36),Z3068,(R Z5070 u84 84),(R (R Z6737 u68 68) u74 74)⟩⟩,⟨⟨Z255,(R u108 (R u106 Z2272 106) 108),Z3397,(R (R (R Z5363 u36 36) u86 86) u96 96)⟩,⟨(R u15 Z762 15),(R Z2479 u44 44),Z3847,(R Z5783 u36 36)⟩,⟨(R u28 Z1402 28),Z2865,(R Z4951 u86 86),(R Z6311 u98 98)⟩,⟨Z1894,(R u127 Z3162 127),(R Z5145 u96 96),(R (R Z6925 u70 70) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z2342,Z3589,(R Z5604 u96 96)⟩,⟨Z941,(R u49 Z2610 49),Z4747,(R (R Z5956 u68 68) u70 70)⟩,⟨Z1496,(R u49 Z2930 49),(R Z5010 u96 96),(R Z6556 u98 98)⟩,⟨Z1937,(R u118 Z3217 118),(R (R Z5205 u84 84) u86 86),(R Z7057 u74 74)⟩⟩,⟨⟨(R u79 Z647 79),(R Z2369 u42 42),Z3645,(R Z5671 u36 36)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R Z2695 u84 84) u114 114),(R Z4863 u36 36),(R Z6052 u70 70)⟩,⟨(R (R Z1550 u86 86) u96 96),(R u90 Z2998 90),Z5047,(R Z6639 u104 104)⟩,⟨Z2038,(R u127 Z3253 127),(R (R Z5267 u84 84) u96 96),(R (R Z7157 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z7750 u98 98) u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u108 (R u106 Z2174 106) 108),(R u127 Z3298 127),(R Z5308 u84 84)⟩,⟨(R u79 Z746 79),(R u63 (R u15 Z2411 15) 63),Z3762,(R Z5757 u36 36)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u118 (R (R Z2805 u86 86) u114 114) 118),(R (R Z4926 u84 84) u96 96),(R Z6140 u74 74)⟩,⟨Z1799,(R u108 Z3105 108),(R (R Z5078 u36 36) u86 86),(R (R Z6786 u68 68) u104 104)⟩⟩,⟨⟨Z267,(R u108 (R u106 Z2280 106) 108),Z3420,(R (R Z5371 u86 86) u96 96)⟩,⟨(R u15 Z766 15),(R u49 Z2510 49),Z3866,Z5812⟩,⟨(R u28 Z1412 28),(R Z2884 u24 24),Z4983,Z6436⟩,⟨(R Z1918 u97 97),(R u127 Z3166 127),(R Z5152 u36 36),(R (R Z6993 u70 70) u98 98)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),Z2347,Z3616,(R Z5615 u36 36)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u113 Z2624 113),(R Z4758 u36 36),(R (R Z5991 u68 68) u98 98)⟩,⟨Z1502,(R u113 Z2953 113),(R Z5015 u36 36),Z6588⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R u118 Z3223 118),(R (R Z5237 u36 36) u84 84),(R Z7106 u74 74)⟩⟩,⟨⟨Z676,Z2377,Z3666,(R (R Z5711 u36 36) u96 96)⟩,⟨(R u88 Z1161 88),(R u49 Z2719 49),Z4870,(R Z6072 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u106 (R u90 Z3007 90) 106),Z5053,(R Z6651 u104 104)⟩,⟨Z2045,(R u127 Z3258 127),(R (R Z5273 u36 36) u84 84),(R (R Z7446 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7800 u104 104),Z158,Z158⟩,(R u108 Z2217 108),Z3324,(R Z5312 u84 84)⟩,⟨(R u79 Z750 79),(R u127 (R u79 Z2437 79) 127),Z3799,(R Z5764 u36 36)⟩,⟨Z1382,(R u127 Z2837 127),(R Z4933 u84 84),(R Z6156 u74 74)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3124,(R Z5128 u36 36),(R (R (R Z6841 u68 68) u98 98) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),(R u108 (R u106 Z2284 106) 108),Z3462,(R (R Z5381 u36 36) u86 86)⟩,⟨(R u79 Z786 79),(R u113 Z2534 113),Z3875,Z5853⟩,⟨Z1452,(R u118 Z2896 118),Z4989,Z6519⟩,⟨Z1924,Z3200,Z5159,(R (R Z7002 u70 70) u104 104)⟩⟩,⟨⟨(R u15 Z519 15),Z2352,Z3620,Z5648⟩,⟨Z980,(R u113 Z2635 113),(R Z4782 u84 84),(R Z6008 u68 68)⟩,⟨Z1510,Z2961,(R Z5020 u36 36),(R Z6604 u104 104)⟩,⟨Z2019,(R u63 Z3235 63),(R Z5246 u84 84),(R Z7125 u74 74)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z2383,Z3692,(R Z5720 u96 96)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R u118 (R u113 Z2733 113) 118),Z4909,(R Z6080 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u127 Z3049 127),(R Z5058 u84 84),Z6664⟩,⟨(R Z2052 u36 36),(R u63 Z3267 63),(R Z5280 u84 84),(R (R Z7690 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z2241,Z3359,(R (R Z5353 u36 36) u86 86)⟩,⟨(R u79 Z755 79),Z2454,Z3830,(R Z5775 u36 36)⟩,⟨(R Z1392 u92 92),(R u127 Z2849 127),(R (R Z4941 u86 86) u96 96),(R Z6168 u74 74)⟩,⟨Z1871,(R u127 Z3151 127),(R (R Z5138 u36 36) u96 96),(R (R Z6868 u68 68) u104 104)⟩⟩,⟨⟨Z353,Z2326,Z3528,(R Z5464 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2549 49),Z3881,(R Z5915 u98 98)⟩,⟨Z1482,Z2912,(R Z5004 u96 96),(R (R Z6543 u98 98) u104 104)⟩,⟨Z1929,(R u118 Z3208 118),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R Z7016 u70 70) u104 104)⟩⟩,⟨⟨(R u28 Z582 28),Z2362,Z3637,(R Z5659 u96 96)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z2671 u36 36),(R Z4855 u96 96),(R Z6020 u68 68)⟩,⟨Z1520,(R (R Z2990 u26 26) u42 42),Z5028,Z6620⟩,⟨(R Z2028 u104 104),(R u127 Z3248 127),(R (R Z5260 u84 84) u96 96),(R (R Z7138 u74 74) u104 104)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R u106 Z2387 106),Z3719,(R Z5730 u96 96)⟩,⟨(R Z1259 u26 26),(R u118 Z2781 118),Z4913,(R Z6092 u70 70)⟩,⟨(R (R (R Z1736 u2 2) u36 36) u42 42),(R u127 Z3057 127),(R Z5065 u84 84),Z6700⟩,⟨(R Z2105 u42 42),(R u63 Z3271 63),(R Z5284 u84 84),Z7708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z7741 u98 98) u104 104),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z2135 u73 73) u97 97),(R u127 Z3292 127),(R Z5305 u84 84)⟩,⟨(R u79 Z743 79),(R u106 Z2393 106),Z3759,(R Z5753 u36 36)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u118 (R (R Z2801 u86 86) u114 114) 118),Z4920,(R (R Z6131 u74 74) u98 98)⟩,⟨(R Z1788 u36 36),Z3071,(R Z5071 u84 84),(R (R (R Z6741 u68 68) u74 74) u104 104)⟩⟩,⟨⟨Z261,(R u108 Z2273 108),Z3399,(R (R Z5365 u86 86) u96 96)⟩,⟨(R u15 Z763 15),(R u108 Z2492 108),Z3848,(R Z5785 u36 36)⟩,⟨(R u28 Z1403 28),Z2876,(R Z4980 u96 96),Z6336⟩,⟨Z1899,(R u127 Z3163 127),(R Z5148 u36 36),(R (R Z6964 u70 70) u104 104)⟩⟩,⟨⟨(R u1 Z415 1),Z2343,Z3591,(R Z5605 u96 96)⟩,⟨Z961,(R u113 Z2621 113),Z4749,(R (R Z5960 u68 68) u74 74)⟩,⟨Z1497,(R u113 Z2940 113),(R Z5011 u96 96),(R Z6559 u98 98)⟩,⟨Z1939,(R u118 Z3218 118),(R (R Z5206 u84 84) u86 86),(R Z7067 u74 74)⟩⟩,⟨⟨(R u79 Z648 79),(R Z2370 u42 42),Z3647,Z5704⟩,⟨Z1129,(R (R Z2696 u84 84) u114 114),(R Z4864 u36 36),(R (R Z6063 u70 70) u98 98)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u106 (R u90 Z3001 90) 106),Z5049,(R Z6640 u104 104)⟩,⟨Z2039,(R u127 Z3254 127),(R (R Z5268 u36 36) u84 84),(R Z7171 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z7751 u98 98) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u106 (R (R Z2187 u74 74) u98 98) 106),Z3317,(R Z5309 u84 84)⟩,⟨(R u79 Z747 79),(R u63 (R u15 Z2417 15) 63),Z3763,(R Z5758 u36 36)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u92 92),(R u63 Z2814 63),(R (R Z4927 u36 36) u84 84),(R (R Z6143 u74 74) u104 104)⟩,⟨Z1808,(R u108 Z3111 108),(R Z5080 u86 86),(R (R Z6811 u68 68) u104 104)⟩⟩,⟨⟨(R Z269 u2 2),(R u108 (R u106 Z2281 106) 108),Z3452,(R (R Z5373 u36 36) u86 86)⟩,⟨(R u15 Z767 15),(R u49 Z2515 49),Z3868,Z5813⟩,⟨(R u28 Z1413 28),(R (R Z2885 u24 24) u54 54),Z4986,Z6440⟩,⟨(R (R Z1920 u69 69) u97 97),Z3175,(R Z5153 u36 36),(R (R (R Z6994 u70 70) u98 98) u104 104)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),Z2348,Z3617,Z5621⟩,⟨(R (R Z969 u67 67) u81 81),(R u113 Z2632 113),(R (R Z4768 u84 84) u86 86),(R (R Z5992 u68 68) u98 98)⟩,⟨Z1503,(R u113 Z2955 113),(R Z5017 u36 36),Z6591⟩,⟨Z1978,Z3226,(R Z5238 u84 84),(R (R Z7118 u74 74) u98 98)⟩⟩,⟨⟨Z688,(R u106 Z2379 106),Z3689,(R (R Z5713 u36 36) u96 96)⟩,⟨(R u88 Z1162 88),(R u118 (R u113 Z2727 113) 118),Z4890,(R (R Z6075 u70 70) u104 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R u106 (R u90 Z3010 90) 106),Z5054,(R Z6652 u104 104)⟩,⟨Z2046,(R u127 Z3261 127),(R (R Z5274 u36 36) u84 84),(R Z7471 u104 104)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),(R u108 Z2218 108),Z3351,(R (R Z5341 u86 86) u96 96)⟩,⟨(R u79 Z751 79),(R u127 (R u79 Z2443 79) 127),Z3823,(R Z5765 u36 36)⟩,⟨(R Z1388 u92 92),(R u127 Z2840 127),(R Z4934 u84 84),(R Z6160 u74 74)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u63 Z3127 63),Z5130,(R (R Z6849 u68 68) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),(R u108 Z2293 108),Z3467,(R Z5384 u86 86)⟩,⟨(R u79 Z788 79),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3878,Z5857⟩,⟨Z1471,(R u118 (R u88 Z2898 88) 118),Z4990,Z6520⟩,⟨Z1925,(R Z3201 u54 54),Z5179,(R (R Z7009 u70 70) u104 104)⟩⟩,⟨⟨(R u79 Z544 79),Z2356,Z3632,Z5650⟩,⟨(R u28 Z990 28),(R u113 Z2636 113),(R Z4783 u84 84),(R Z6015 u68 68)⟩,⟨Z1514,Z2965,Z5024,Z6607⟩,⟨(R Z2024 u104 104),(R u63 Z3239 63),(R Z5256 u84 84),(R Z7127 u74 74)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z2384,Z3697,(R Z5721 u96 96)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R u113 Z2739 113),(R Z4910 u96 96),(R Z6087 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u127 Z3050 127),(R Z5060 u84 84),Z6671⟩,⟨(R Z2055 u36 36),(R u63 Z3268 63),(R Z5281 u84 84),(R Z7693 u98 98)⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u36 36),(R u108 (R u106 Z2269 106) 108),Z3372,(R Z5355 u86 86)⟩,⟨(R u15 Z759 15),(R Z2475 u44 44),Z3831,(R Z5777 u36 36)⟩,⟨(R u28 Z1399 28),(R u127 Z2850 127),(R (R Z4942 u36 36) u86 86),(R Z6256 u98 98)⟩,⟨Z1873,(R u127 Z3152 127),(R Z5139 u96 96),(R (R Z6890 u70 70) u74 74)⟩⟩,⟨⟨Z366,Z2327,Z3531,(R (R Z5598 u36 36) u96 96)⟩,⟨(R u49 (R u1 Z830 1) 49),Z2594,Z3886,Z5931⟩,⟨Z1491,(R u49 Z2920 49),(R Z5007 u96 96),(R (R Z6544 u98 98) u104 104)⟩,⟨Z1931,(R u118 Z3211 118),(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R Z7018 u70 70) u104 104)⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u92 92),Z2363,Z3639,(R Z5660 u96 96)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2678,(R Z4859 u36 36),(R Z6027 u68 68)⟩,⟨(R u90 Z1532 90),Z2992,Z5034,Z6627⟩,⟨Z2032,(R u127 Z3249 127),(R (R Z5264 u84 84) u96 96),(R Z7144 u74 74)⟩⟩,⟨⟨(R u15 Z730 15),Z2389,Z3739,(R Z5739 u96 96)⟩,⟨(R Z1260 u26 26),(R u118 Z2782 118),Z4916,(R Z6099 u70 70)⟩,⟨(R (R Z1737 u2 2) u42 42),(R u127 Z3061 127),(R Z5067 u84 84),Z6707⟩,⟨Z2109,(R u63 Z3272 63),(R Z5290 u84 84),(R Z7714 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z7744 u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u108 (R u106 Z2163 106) 108),(R u127 Z3293 127),(R Z5306 u84 84)⟩,⟨(R u79 Z744 79),Z2398,Z3760,(R Z5755 u36 36)⟩,⟨(R u90 Z1321 90),(R u118 (R (R Z2802 u86 86) u114 114) 118),(R (R Z4921 u84 84) u86 86),(R (R Z6132 u74 74) u98 98)⟩,⟨Z1796,(R u28 Z3075 28),(R Z5072 u84 84),(R (R Z6747 u68 68) u74 74)⟩⟩,⟨⟨Z262,(R u108 Z2274 108),Z3412,(R (R Z5369 u86 86) u96 96)⟩,⟨(R u15 Z764 15),(R Z2504 u104 104),Z3854,Z5803⟩,⟨(R u28 Z1404 28),(R (R Z2882 u24 24) u54 54),(R Z4981 u36 36),(R Z6411 u98 98)⟩,⟨Z1900,(R u127 Z3164 127),(R Z5149 u36 36),(R (R Z6985 u70 70) u104 104)⟩⟩,⟨⟨(R u1 Z426 1),Z2344,Z3613,(R Z5606 u96 96)⟩,⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R u113 Z2622 113),Z4750,(R Z5980 u68 68)⟩,⟨Z1499,(R u113 Z2943 113),(R Z5012 u36 36),(R Z6560 u98 98)⟩,⟨Z1942,(R u118 Z3220 118),(R (R Z5207 u84 84) u86 86),(R Z7081 u74 74)⟩⟩,⟨⟨(R u79 Z660 79),(R u106 Z2375 106),Z3661,(R (R Z5708 u36 36) u96 96)⟩,⟨(R u88 Z1156 88),(R (R Z2697 u84 84) u114 114),(R Z4865 u36 36),(R (R Z6064 u70 70) u98 98)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u106 Z3003 106),Z5050,(R Z6643 u104 104)⟩,⟨Z2040,(R u127 Z3255 127),(R (R Z5269 u36 36) u84 84),Z7350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z7753 u98 98) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z2212 u44 44),Z3318,(R Z5310 u84 84)⟩,⟨(R u79 Z748 79),(R u63 (R u15 Z2420 15) 63),Z3764,(R Z5762 u36 36)⟩,⟨Z1341,(R u63 Z2815 63),(R Z4928 u84 84),(R (R Z6144 u74 74) u104 104)⟩,⟨(R Z1812 u97 97),(R u108 Z3114 108),(R Z5084 u86 86),(R (R Z6832 u68 68) u104 104)⟩⟩,⟨⟨(R Z270 u2 2),(R u108 (R u106 Z2282 106) 108),Z3456,(R (R Z5374 u36 36) u86 86)⟩,⟨(R u15 Z768 15),(R u113 Z2530 113),Z3873,Z5824⟩,⟨(R u28 Z1414 28),(R u118 Z2886 118),Z4987,(R Z6495 u98 98)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3177,(R Z5156 u36 36),(R (R Z6997 u70 70) u98 98)⟩⟩,⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),Z2350,Z3618,Z5623⟩,⟨(R u28 Z978 28),(R u113 Z2633 113),(R (R Z4774 u36 36) u84 84),(R (R Z6001 u68 68) u104 104)⟩,⟨Z1504,(R u113 Z2956 113),(R Z5018 u36 36),Z6599⟩,⟨Z2015,(R u63 Z3232 63),(R Z5243 u84 84),(R Z7119 u74 74)⟩⟩,⟨⟨Z689,(R u106 Z2380 106),Z3690,(R (R Z5715 u36 36) u96 96)⟩,⟨Z1181,(R u118 (R u113 Z2731 113) 118),(R Z4904 u84 84),(R (R Z6076 u70 70) u104 104)⟩,⟨(R Z1630 u24 24),(R u63 Z3024 63),Z5056,Z6660⟩,⟨Z2050,(R u127 Z3263 127),(R (R Z5275 u36 36) u84 84),(R (R Z7590 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),(R u108 Z2223 108),Z3352,(R (R Z5342 u36 36) u86 86)⟩,⟨(R u79 Z753 79),(R u127 (R u79 Z2446 79) 127),Z3826,(R Z5767 u36 36)⟩,⟨(R Z1389 u92 92),(R u127 Z2841 127),(R Z4935 u84 84),(R Z6166 u74 74)⟩,⟨(R u108 Z1852 108),(R u63 Z3128 63),Z5134,(R (R Z6856 u68 68) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),Z2300,Z3498,(R Z5386 u86 86)⟩,⟨(R u79 Z789 79),(R u49 Z2543 49),Z3879,Z5858⟩,⟨Z1478,(R u118 (R u88 Z2900 88) 118),(R (R Z5002 u36 36) u96 96),(R Z6535 u98 98)⟩,⟨Z1926,(R Z3202 u54 54),Z5189,(R Z7012 u70 70)⟩⟩,⟨⟨(R u79 Z557 79),Z2357,Z3633,(R (R Z5653 u36 36) u96 96)⟩,⟨Z1025,(R Z2668 u36 36),(R (R Z4789 u36 36) u86 86),(R Z6016 u68 68)⟩,⟨Z1515,Z2976,Z5025,Z6616⟩,⟨(R Z2025 u104 104),(R u63 Z3241 63),(R (R (R Z5258 u36 36) u84 84) u96 96),(R (R (R Z7130 u74 74) u98 98) u104 104)⟩⟩,⟨⟨(R Z720 u74 74),(R u106 Z2385 106),Z3701,(R Z5723 u96 96)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R u113 Z2744 113),(R Z4911 u36 36),(R Z6088 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u127 Z3051 127),(R (R Z5063 u36 36) u84 84),Z6692⟩,⟨Z2083,(R u63 Z3269 63),(R Z5282 u84 84),(R Z7694 u98 98)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u108 (R u106 Z2270 106) 108),Z3380,(R Z5359 u86 86)⟩,⟨(R u15 Z760 15),(R Z2477 u44 44),Z3832,(R Z5778 u36 36)⟩,⟨(R u28 Z1400 28),(R u127 Z2852 127),(R Z4949 u86 86),Z6280⟩,⟨Z1892,(R u127 Z3153 127),(R Z5140 u96 96),(R (R (R Z6894 u70 70) u74 74) u104 104)⟩⟩,⟨⟨(R Z377 u24 24),Z2329,Z3553,(R Z5599 u96 96)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2597 49),(R Z4734 u84 84),Z5942⟩,⟨Z1494,(R u49 Z2921 49),(R Z5008 u96 96),(R Z6547 u98 98)⟩,⟨Z1933,(R u118 Z3212 118),(R (R Z5199 u84 84) u86 86),(R (R Z7019 u70 70) u104 104)⟩⟩,⟨⟨(R u15 Z621 15),Z2364,Z3641,(R Z5663 u36 36)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z2690,(R Z4860 u36 36),(R Z6028 u68 68)⟩,⟨(R u90 Z1533 90),(R u90 Z2995 90),Z5035,(R Z6631 u104 104)⟩,⟨Z2033,(R u127 Z3250 127),(R (R Z5265 u84 84) u96 96),(R Z7151 u74 74)⟩⟩,⟨⟨(R u15 Z734 15),Z2390,Z3745,(R Z5748 u96 96)⟩,⟨(R u90 Z1262 90),(R u118 Z2787 118),Z4917,(R Z6100 u70 70)⟩,⟨Z1765,(R u127 Z3062 127),(R Z5068 u84 84),Z6708⟩,⟨(R u106 Z2110 106),(R u63 Z3273 63),(R Z5299 u84 84),(R Z7715 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12767 ok12767)
