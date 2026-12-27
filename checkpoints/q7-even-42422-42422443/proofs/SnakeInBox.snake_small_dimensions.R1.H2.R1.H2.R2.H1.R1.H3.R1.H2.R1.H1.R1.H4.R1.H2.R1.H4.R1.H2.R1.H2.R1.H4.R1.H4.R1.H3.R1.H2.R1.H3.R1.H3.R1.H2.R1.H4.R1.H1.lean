import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s34833 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326247) (lf 9002956967253887303740) (lf 90117)) (node (lf 10773348927598900822020) (lf 1080973872671359048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478159274122) (lf 8855401031261475225664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590604) (lf 9395699724) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 3359063) (lf 9003002018643323879512) (lf 1155085)) (node (lf 31339638579221) (lf 900799095949033488) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 882810540257738772) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 8117414150532183326740) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801187861) (lf 878307490117713936) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109995) (lf 11677630510) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675210) (lf 12819333180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332443) (lf 972892974139195428) (lf 8255332443) (lf 8255332443))) (node (node (lf 86322065875085) (lf 16107724912) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 16107044948) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 11408850952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 8707709977384637136946) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204363) (lf 3424567) (lf 134153572876356) (lf 1204363)) (node (lf 129205167022219) (lf 119859854393428) (lf 129205167022219) (lf 129205167022219)) (node (lf 130306960629963) (lf 9150548940839411433544) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584211023) (lf 8707745985290935238668) (lf 7584211023) (lf 7584211023))) (node (node (lf 918820095555379338) (lf 3228003) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325524299797) (lf 117658213859356) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587207) (lf 122606955348004) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028069) (lf 7969939277134040809492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659591) (lf 878307490923020316) (lf 5838659591) (lf 5838659591)) (node (lf 68723570810909) (lf 136351522422836) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369941) (lf 1098986074036666436) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 107756703383590) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117288054694580748428) (lf 918841538447507508) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 6863008549512073887796) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 990899676335603720) (lf 7449927719) (lf 7449927719)) (node (lf 17249018097) (lf 8117540267814424346674) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 129755660517446) (lf 10000375941)) (node (lf 1581231) (lf 6641530507245635469328) (lf 1581231) (lf 1581231)) (node (lf 61028197556239) (lf 9150666042126304673878) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 8117540246923703418892) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3309941) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 8043600157037493141532) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 860285396771553322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 11945787428) (lf 16712130791) (lf 16712130791))) (node (node (lf 14496743572) (lf 12080144436) (lf 14496743572) (lf 14496743572)) (node (lf 1135012671898730652) (lf 117660227125306) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138553297944732) (lf 16376389748) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224653533) (lf 15838576678) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1826977) (lf 963877534855512118) (lf 1826977) (lf 1826977)) (node (lf 8486466154191170060422) (lf 9298059832039456702516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974501) (lf 1062970465587003400) (lf 1974501) (lf 1974501)) (node (lf 3326217) (lf 1098987168514752568) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188989885118226436) (lf 3162443) (lf 120960372670546) (lf 1188989885118226436)) (node (lf 102816619602099) (lf 138548129792016) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 1004410478438940684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 801722100888158228) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 9298077833243826683932) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 990896933328093234) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466033208) (lf 909834881834975268) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627467) (lf 13690830915) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 119860189937736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942187) (lf 81367618715656) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 7305793452179133595690) (lf 1007735) (lf 1007735))) (node (node (lf 532513) (lf 918841539252813888) (lf 532513) (lf 532513)) (node (lf 99740291179273090748661770) (lf 9150666024534118629430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 846753699786440716) (lf 15906726091) (lf 15906726091)) (node (lf 3473693) (lf 1099008059235991608) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 8707854098070271393852) (lf 155655)) (node (lf 10846928735012479320070) (lf 1080976073842098252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 9298239982621621616704) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091621) (lf 7231970430594467725324) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524299827) (lf 1134986279256752144) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076821) (lf 909832138022010900) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306045013) (lf 7969876226739257507860) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 83418980840616371454885892) (lf 963877532305375248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150619963546) (lf 136351119769646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1004411581708681284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 990910671452045348) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 16912769148) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412128261) (lf 131955757547606) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 1062947375842476040) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 9002893911361545863218) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 9002956971651933814852) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 138551552344148) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793800333) (lf 981896874993287244) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 9002902897670079692812) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973579) (lf 3244397) (lf 1140973579) (lf 1140973579)) (node (lf 134702322573461) (lf 138548935098396) (lf 134702322573461) (lf 134702322573461)) (node (lf 12617969311018801217558) (lf 14965735460) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1135043461982863588) (lf 9003001981259928535060) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1499287) (lf 89620667334684) (lf 1499287) (lf 1499287)) (node (lf 106115557187741) (lf 109963377180726) (lf 106115557187741) (lf 106115557187741)) (node (lf 8389369885) (lf 1004418178912763974) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 990895278289027110) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 963877534721294388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 8855256909476329340980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023655) (lf 13556596744) (lf 2023655) (lf 2023655)) (node (lf 3162371) (lf 12616958008) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3227973) (lf 9003002008747719229510) (lf 1105927)) (node (lf 1581201) (lf 95667175669776) (lf 1581201) (lf 1581201)) (node (lf 131405532717255) (lf 1564680) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723052) (lf 9003074034455920082956) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 9297996768450533867548) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882133) (lf 12819185706) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880247) (lf 107756703383588) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378259) (lf 13087719478) (lf 1946378259) (lf 1946378259)) (node (lf 532543) (lf 109964048269376) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 1099000918718709842) (lf 1827031) (lf 1827031)) (node (lf 139104664527037) (lf 1098999263142838310) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826971) (lf 1135014320695902262) (lf 1826971) (lf 1826971)) (node (lf 40136939708425) (lf 981883680853753908) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081609) (lf 7231790286609372577804) (lf 16712081609) (lf 16712081609)) (node (lf 3375377) (lf 14093533240) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2885902347) (lf 3342667) (lf 129756868477016) (lf 2885902347)) (node (lf 133603213615283) (lf 7600869285471334072336) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380672499858) (lf 1004421473555382284) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 6936777493816350752788) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 67624059232299) (lf 1080949679992766492) (lf 67624059232299) (lf 67624059232299)) (node (lf 67626072694859) (lf 122608163455032) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554777) (lf 990899676335603748) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1286173) (lf 688163) (lf 1286173) (lf 1286173)) (node (lf 12953559201) (lf 113263388508236) (lf 12953559201) (lf 12953559201)) (node (lf 1990885) (lf 990873288056143880) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 115460130095146) (lf 2105595) (lf 2105595))) (node (node (lf 1319057) (lf 963875884313002048) (lf 1319057) (lf 1319057)) (node (lf 129206509478091) (lf 9298059835337991585850) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 7231889365801174908940) (lf 16846250187) (lf 16846250187)) (node (lf 3473695) (lf 8117450201319434911804) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 111063828348996) (lf 1106053)) (node (lf 32438747488267) (lf 981897979403911246) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625468997) (lf 9150503904843137646664) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416036) (lf 8707709956493916209164) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 112710479093899) (lf 3375457) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538930286629) (lf 98966515908636) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672045637) (lf 1004418175557320724) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187077582389300) (lf 8117459186528457113620) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516339626131) (lf 10469269532) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026781) (lf 105565196386356) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369947) (lf 14966882372) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 1099008059235991588) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 878301994572759086) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681115941660810297348) (lf 138553095848026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941733) (lf 458760) (lf 1941733) (lf 1941733)) (node (lf 1056889) (lf 111062620389426) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 8707854102468317904964) (lf 2483101701)) (node (lf 61026049810471) (lf 1117010368419266646) (lf 61026049810471) (lf 61026049810471)) (node (lf 990904631520952460) (lf 9150548943038434689100) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194319) (lf 9002920912068589207564) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239495) (lf 3375473) (lf 3154239495) (lf 3154239495)) (node (lf 1098981675319574676) (lf 7379508363183486566428) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804250415315) (lf 1564708) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 108856349081636) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 117659958689846) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718491165) (lf 14966931530) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067245789) (lf 945863679390810150) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221207) (lf 837769597188259894) (lf 221207) (lf 221207)) (node (lf 113812943986823) (lf 7379562419573154644020) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712081639) (lf 14764703752) (lf 16712081639) (lf 16712081639)) (node (lf 3285391) (lf 909834881834975288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 120959835799626) (lf 4765048839)) (node (lf 131954281660560) (lf 105562780467216) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998051014) (lf 134155384815624) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194349) (lf 882786895388770324) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784712) (lf 3219847) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135252682399894) (lf 9150449837458353291292) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973385289) (lf 1099000916034355242) (lf 5973385289) (lf 5973385289)) (node (lf 9150697582724241866934) (lf 120952453529636) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107127827) (lf 12885426211) (lf 6107127827) (lf 6107127827)) (node (lf 1581247) (lf 117660629778496) (lf 1581247) (lf 1581247)) (node (lf 1585337443753328672) (lf 1099008066416705644) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 9445872513900345131196) (lf 7748434245155675324458) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564815) (lf 927848738104918074) (lf 1564815) (lf 1564815)) (node (lf 119310502125765) (lf 7527136373262611120182) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664420122824) (lf 801717702841630732) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3522833) (lf 16375513144) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11476770955) (lf 3457359) (lf 134156257230956) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 7896026197850478526480) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076883) (lf 122605478903828) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880243) (lf 9002812830075578630164) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191309338) (lf 1564728) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16712114393) (lf 1098987168514752548) (lf 16712114393) (lf 16712114393))) (node (node (lf 51131384569877) (lf 14362632278) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 131955086458956) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 3758391304) (lf 1990887) (lf 1990887)) (node (lf 2105535) (lf 9003001993354556440618) (lf 2105535) (lf 2105535))) (node (node (lf 319523) (lf 1080971125838446656) (lf 319523) (lf 319523)) (node (lf 129206375243915) (lf 7527172407557188288576) (lf 129206375243915) (lf 129206375243915)) (node (lf 1941613) (lf 7231925394598193938444) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 111063291478076) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 115461874925636) (lf 1597573)) (node (lf 10994736881380117200906) (lf 1135020368882270286) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249052438445024641036) (lf 981894675970031688) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135039063399366860) (lf 107761535320076) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 112710479093893) (lf 3490145) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 1062954525352886292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187076642734132) (lf 118757188632596) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 99516339626117) (lf 878297595318222876) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860061) (lf 12080283700) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294557) (lf 1004421477313478724) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084845) (lf 97860293378086) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572181645) (lf 1080971124630487086) (lf 121506572181645) (lf 121506572181645)) (node (lf 918844288368394372) (lf 6715425586424339398702) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 891820483057057800) (lf 15906676933) (lf 15906676933)) (node (lf 1056833) (lf 120958225186866) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 8707773038774536716358) (lf 4630618117)) (node (lf 16040452267) (lf 1117024662070427760) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097415308) (lf 1080983764853276756) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911055) (lf 129751768203276) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3506545) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 8855247889082935050268) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 134155384815652) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 97860293378084) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942549) (lf 11678277678) (lf 14563942549) (lf 14563942549)) (node (lf 139100905971869) (lf 105565599039546) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053766813) (lf 14967079004) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067049149) (lf 1062958370958917670) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319067) (lf 927848737836482614) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 8855301945472603127860) (lf 118211393151111) (lf 118211393151111)) (node (lf 2040039) (lf 990907372917112840) (lf 2040039) (lf 2040039)) (node (lf 3350935) (lf 990899676335603768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188959098322862084) (lf 3293511) (lf 8707854105766852788298) (lf 1188959098322862084)) (node (lf 63225878470707) (lf 117657408552976) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092016033906830) (lf 105012756152332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105585) (lf 972858889278357524) (lf 2105585) (lf 2105585))) (node (node (lf 87970662170764) (lf 3441021) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023605) (lf 8043681221830785957916) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384969) (lf 1004406082942500914) (lf 14564384969) (lf 14564384969)) (node (lf 66528305946681) (lf 972880879511109668) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550643867) (lf 13423108168) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 138551351017536) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 9395339272) (lf 876645) (lf 876645)) (node (lf 9445872510601273245884) (lf 882798990016839722) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346525) (lf 981891933633462330) (lf 4362346525) (lf 4362346525)) (node (lf 118760746303684) (lf 981884780365381686) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255266891) (lf 9395535884) (lf 8255266891) (lf 8255266891)) (node (lf 3326229) (lf 1098993765584617528) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476885643) (lf 3277139) (lf 8707854110164899299410) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 864770298930003984) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995625029) (lf 105013293023252) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 945837291111645204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 878297594512916496) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 105564793733166) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733373595) (lf 129757338239032) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 14496235556) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 14631329882) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 131955220676686) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 118753161674760) (lf 1925315) (lf 1925315)) (node (lf 2056383) (lf 972875381952938034) (lf 2056383) (lf 2056383))) (node (node (lf 1466531) (lf 927851485340483656) (lf 1466531) (lf 1466531)) (node (lf 8634058124478226456770) (lf 918839882737614912) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630988) (lf 8707664920497642422284) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326245) (lf 118759872987196) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 8117540273311982485564) (lf 155653)) (node (lf 30239724199943) (lf 1080973874818842696) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679437) (lf 9150548936441364922432) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314358860) (lf 990868890009927692) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 15944059559947) (lf 3408215) (lf 9003074076237361938520) (lf 15944059559947)) (node (lf 64325255864371) (lf 963849490866536464) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158293) (lf 1004410478975811604) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867109) (lf 9002857866071852417044) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182836931262867980292) (lf 900827137522073616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010609527555859234970) (lf 117659421818926) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8191345281055680184474) (lf 945860937725395004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 990907372917112868) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 16644333688) (lf 103914386186389) (lf 103914386186389)) (node (lf 46734412161093) (lf 16643981396) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 97860293378056) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 9002857882564526833714) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335435) (lf 3178809) (lf 7969939303522319876164) (lf 1335435)) (node (lf 837765199679471754) (lf 131954482479188) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793849485) (lf 9298276015816687157320) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 9002893890470824935436) (lf 7584210991) (lf 7584210991))) (node (node (lf 918820095354028164) (lf 3309923) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 119857237147676) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 105015306240036) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028021) (lf 8117513229723985657876) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838921751) (lf 900809546141335580) (lf 5838921751) (lf 5838921751)) (node (lf 11658900736126696767540) (lf 138550545711156) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6241820701) (lf 1099000917779185732) (lf 6241820701) (lf 6241820701)) (node (lf 68727329235005) (lf 458790) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939732) (lf 927848737702264884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834058006599) (lf 7084369478396991160372) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 1062957271447273480) (lf 7986798631) (lf 7986798631)) (node (lf 17249018049) (lf 9002983983354093436978) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 134153707094086) (lf 13221601413)) (node (lf 1433745) (lf 6862891436130552741904) (lf 1433745) (lf 1433745)) (node (lf 1504245711217672206) (lf 105012755791880) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 1657395039200723052) (lf 8707836057283482812428) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 3342709) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 7084387479601361141788) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 105014769418282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 972875381952888868) (lf 16712130775) (lf 16712130775))) (node (node (lf 14496825494) (lf 13087703092) (lf 14496825494) (lf 14496825494)) (node (lf 1135011022429913244) (lf 131953878499386) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1135028616763637916) (lf 990907379560972370) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 141304224653501) (lf 16375513126) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269911) (lf 981891933365026870) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 9298077846437966217268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711983305) (lf 1098999263142838280) (lf 16711983305) (lf 16711983305)) (node (lf 3178765) (lf 13556596792) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138699) (lf 3195211) (lf 129756465823826) (lf 1138699)) (node (lf 100617462112403) (lf 6715425569931664982032) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020455122562727954) (lf 12818939916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 882786895388786708) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422740499) (lf 3408255) (lf 3422740499) (lf 3422740499)) (node (lf 33539064487979) (lf 927827290783072284) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 1062954527366152242) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259286072) (lf 13153894436) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14698111115) (lf 13691805772) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 131954818023496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 882786895388639240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 107763548586026) (lf 1007727) (lf 1007727))) (node (node (lf 1319069) (lf 927848738507571264) (lf 1319069) (lf 1319069)) (node (lf 99740291233316286277107722) (lf 7379562422871689527354) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 882782497342275596) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 7453367414664683094076) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548871) (lf 3326251) (lf 9003002003250161090620) (lf 548871)) (node (lf 10847144907794593103878) (lf 1135019269370642508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59929625469003) (lf 918844280784126024) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091597) (lf 7453331359479384997900) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887797112474035109892) (lf 3391835) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 29140480991253) (lf 9150548910053085855760) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 12819005460) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305913909) (lf 8117450179329202356244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645553156100) (lf 981891930814890000) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9224227823600260169882) (lf 138550143057966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 909834889686761540) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1062968266563715108) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 16912449603) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115943860034904130) (lf 136353804124246) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 1098976173398310920) (lf 7852564549) (lf 7852564549)) (node (lf 1056893) (lf 108863597101106) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1089541) (lf 3359035) (lf 8117540277710028996676) (lf 1089541)) (node (lf 8633913991695749628042) (lf 981902379597906006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886822541) (lf 1080976068271833164) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 111060070252556) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3309933) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460757) (lf 6715425576528734748700) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104419557713788950) (lf 122608163455012) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9298276040563618513076) (lf 3758407716) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1761431) (lf 107212853379100) (lf 1761431) (lf 1761431)) (node (lf 139101174472891) (lf 112162400469046) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556749) (lf 1004421477447696454) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672121417788) (lf 1062952873400696870) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 981891933230809140) (lf 270363) (lf 270363)) (node (lf 98531217821735768159698950) (lf 7379535397975390371892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892551) (lf 972888576092618760) (lf 1892551) (lf 1892551)) (node (lf 3187075) (lf 945859281344233528) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 9003074066341757288518) (lf 1543577607)) (node (lf 1974465) (lf 98965710602256) (lf 1974465) (lf 1974465)) (node (lf 113813078204559) (lf 1826824) (lf 113813078204559) (lf 113813078204559)) (node (lf 202318730371182) (lf 801722100888141844) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 18143082815497) (lf 3449251) (lf 18143082815497) (lf 18143082815497)) (node (lf 104465887019158) (lf 864776895999770652) (lf 104465887019158) (lf 104465887019158)) (node (lf 5973401673) (lf 945860936517435434) (lf 5973401673) (lf 5973401673)) (node (lf 16577781975) (lf 111055640920100) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 12483584058) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 112163071557696) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 990910678095855704) (lf 1827023) (lf 1827023)) (node (lf 139104664395965) (lf 7231925411090868355114) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237135) (lf 864793393975787578) (lf 1237135) (lf 1237135)) (node (lf 48933166964745) (lf 1080962874132299828) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040049) (lf 81373255860236) (lf 2040049) (lf 2040049)) (node (lf 3408145) (lf 14496235576) (lf 3408145) (lf 3408145)))) (node (node (node (lf 5033517067) (lf 3391821) (lf 134154915053656) (lf 5033517067)) (node (lf 133602810945683) (lf 810727103401459728) (lf 133602810945683) (lf 133602810945683)) (node (lf 1089988771729391762) (lf 1062954524816015372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 7231925398996240449556) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 1335363) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 1116978477548601372) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696388745191374922) (lf 107764957872184) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16712130777) (lf 1062957271447273508) (lf 16712130777) (lf 16712130777))) (node (node (lf 51129237069837) (lf 1335380) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559293) (lf 13690896460) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 1062930883167813640) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 118758665027626) (lf 2105591) (lf 2105591))) (node (node (lf 1581217) (lf 963877535526600768) (lf 1581217) (lf 1581217)) (node (lf 113813212455051) (lf 981886979388637242) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 93467883945996) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 8707746011679214305340) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 8117477227315245695044) (lf 1138821)) (node (lf 58827831894059) (lf 981897981551394894) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458639373) (lf 9298077857433082495048) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994218402152652) (lf 9002857861673805905932) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 86321394720901) (lf 3408225) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286613) (lf 100066027552796) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 972882532805312532) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582258228) (lf 9002902902068126203924) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10537312389) (lf 10940022812) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 109963242962996) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869853) (lf 945863686705791044) (lf 6241869853) (lf 6241869853)) (node (lf 16846250171) (lf 882798990016725030) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 927848737299611694) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943859833552900) (lf 136355548954736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2007269) (lf 134148203675656) (lf 2007269) (lf 2007269)) (node (lf 8658034753) (lf 7969903264829696196658) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3277117) (lf 9003002007648207601732) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 1135024766928781398) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062962225558880396) (lf 9298140910026889052236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194287) (lf 115458116829196) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3441009) (lf 5301985295) (lf 5301985295)) (node (lf 134152566751380) (lf 7527082315773431414812) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748119) (lf 1826852) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982748852) (lf 311332) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429642887) (lf 1080971123422527516) (lf 14429642887) (lf 14429642887)) (node (lf 106115557138589) (lf 119858981978166) (lf 106115557138589) (lf 106115557138589)) (node (lf 105181121517887267174711324) (lf 14094426194) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139105067245757) (lf 1062957271447273510) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221199) (lf 878304194132918326) (lf 221199) (lf 221199)) (node (lf 127008023060679) (lf 7527136372163099492404) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175128777) (lf 15838576648) (lf 16175128777) (lf 16175128777)) (node (lf 3293443) (lf 13153894456) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 129755928952906) (lf 13355835527)) (node (lf 1466419) (lf 109960827043856) (lf 1466419) (lf 1466419)) (node (lf 999912930287337614) (lf 860268902083624972) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974511) (lf 891794094777729044) (lf 1974511) (lf 1974511))) (node (node (lf 1224996691971768328) (lf 3375485) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953558581) (lf 9298023790048298139676) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 105015306289202) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 129749620293668) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 12886237248) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 119859653066816) (lf 1564859) (lf 1564859)) (node (lf 193522637176864) (lf 666609712007053320) (lf 193522637176864) (lf 193522637176864)) (node (lf 9445872513900345000124) (lf 7969795174040592597034) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627507527822) (lf 107214866645050) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490512069) (lf 864791189650931766) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 76969572335628) (lf 1925227) (lf 1925227)) (node (lf 3178773) (lf 972892974139195448) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13624254603) (lf 3490127) (lf 8117540285406610391122) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 9150404794865009737744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972369477) (lf 860280997248581652) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315731) (lf 846758097833099284) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 10939924496) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 98967723868206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439179) (lf 122609640030264) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018073) (lf 13556596772) (lf 17249018073) (lf 17249018073))) (node (node (lf 51131384569869) (lf 14362894422) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 136353133035596) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 107756703219720) (lf 1892547) (lf 1892547)) (node (lf 2056439) (lf 846774590507515954) (lf 2056439) (lf 2056439))) (node (node (lf 352291) (lf 1116998271643877440) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 900825484228100160) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 7305712370893166362636) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227941) (lf 8707773033276978577468) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 118760409858116) (lf 1138823)) (node (lf 102816082649227) (lf 117658683621460) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849541) (lf 1080973869248577608) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 7748515293456293724172) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3514795) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864341) (lf 112160655638556) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 1098983322371915796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028083) (lf 120956211920916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 810733704834072708) (lf 878300893853155356) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221977629) (lf 117659824472116) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398229021) (lf 990899682979577924) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732019293) (lf 846774590507466790) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730837) (lf 1135014320159031342) (lf 121508719730837) (lf 121508719730837)) (node (lf 8412634141899923931268) (lf 7084360467899201519662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 13153894408) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 129754318340146) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 115462009143366) (lf 2483200005)) (node (lf 16040452239) (lf 1135039060579942512) (lf 16040452239) (lf 16040452239)) (node (lf 1695823) (lf 1135026961187029076) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 134149814779916) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3539313) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 9297969746852769595420) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 1564710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 846774590507466788) (lf 7986798647) (lf 7986798647))) (node (node (lf 10738647188) (lf 11677491246) (lf 10738647188) (lf 10738647188)) (node (lf 864795044787683484) (lf 109963645616186) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 139103053652125) (lf 15839256684) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224719085) (lf 14093533222) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319063) (lf 100066497560630) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 7527172400960118521908) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892553) (lf 1098993765584617480) (lf 1892553) (lf 1892553)) (node (lf 3178761) (lf 1062957271447273528) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 9003002010946742485066) (lf 9740205138888510980100)) (node (lf 92487031319406406334308386) (lf 119856431841296) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728595) (lf 122604942196748) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 990873288056274964) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331252) (lf 918820091528314908) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16711885015) (lf 882810542271004722) (lf 16711885015) (lf 16711885015)) (node (lf 13872528070710259515480) (lf 990895278289027108) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698127515) (lf 13423370312) (lf 14698127515) (lf 14698127515)) (node (lf 70922862567481) (lf 112163608428616) (lf 70922862567481) (lf 70922862567481)) (node (lf 942181) (lf 1098955282677071880) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 891806189405798442) (lf 1056891) (lf 1056891))) (node (node (lf 270365) (lf 1080971125435793466) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 1116992771199762486) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 990868890009763852) (lf 7181262891) (lf 7181262891)) (node (lf 3375389) (lf 1098997064119550008) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624369291) (lf 3293523) (lf 9003002015344788996178) (lf 13624369291)) (node (lf 1482805) (lf 9150449830861283524624) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 122605479067668) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 1062930883168108564) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 878300893047848976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 109962840309806) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855819) (lf 134153237332024) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615723) (lf 14764703780) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 16107044899) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 136353267253326) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 134148203511816) (lf 1925283) (lf 1925283)) (node (lf 2023663) (lf 1062947375842525234) (lf 2023663) (lf 2023663))) (node (node (lf 1315079680977813508) (lf 109962102210632) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8043708269824413548682) (lf 9150503900445091135552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788193594314408036) (lf 846753699786588172) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162407) (lf 120958896275516) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 8707836083671761879100) (lf 286725)) (node (lf 56628540203047) (lf 112163272949836) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 8855419045659984740416) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091627) (lf 1062926485121597452) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559941) (lf 3424599) (lf 9003074078436385194076) (lf 15944059559941)) (node (lf 33538661834789) (lf 981863889644453904) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133264076869) (lf 891817739512496148) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867093) (lf 107762072190996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981059645553156114) (lf 927848735286345744) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9224227824150620029098) (lf 119858445107246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 1099000917242314812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1062964968028782628) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230805) (lf 16644595832) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734143692805) (lf 16912449620) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852630117) (lf 882803388063301640) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 107764085456946) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3211577) (lf 8117513256112264724548) (lf 1597579)) (node (lf 1053944579064422562) (lf 136350381572180) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130305886871693) (lf 927853679062138956) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960527) (lf 108861046964236) (lf 7449960527) (lf 7449960527))) (node (node (lf 918820095555379332) (lf 3342691) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103915996995733) (lf 131951865233436) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 122607492284452) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205941) (lf 9002956945263654748180) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237139) (lf 927831143905607708) (lf 1237139) (lf 1237139)) (node (lf 11658900734477227950108) (lf 102266795671606) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8389369933) (lf 13289119814) (lf 8389369933) (lf 8389369933)) (node (lf 68726792364093) (lf 134148203675686) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939724) (lf 98966985932852) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687948871) (lf 7600878312461798129716) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1098986069003108360) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 9003001997752602951730) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 8707809067571555745862) (lf 13221666949)) (node (lf 1974447) (lf 7084252365015470014480) (lf 1974447) (lf 1974447)) (node (lf 1504262753983479822) (lf 105015977410568) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1657395039200723052) (lf 8707854071681992327180) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892968591) (lf 3252619) (lf 13892968591) (lf 13892968591)) (node (lf 65424633159703) (lf 837755298235498524) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 122606955462698) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 1098976173398310948) (lf 16712130743) (lf 16712130743))) (node (node (lf 14496825492) (lf 12215148598) (lf 14496825492) (lf 14496825492)) (node (lf 1135012671898681500) (lf 136351925076026) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 138553297830044) (lf 1062964973599031378) (lf 138553297830044) (lf 138553297830044)) (node (lf 141304224522429) (lf 1098993765584617510) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269903) (lf 1080971125167358006) (lf 1269903) (lf 1269903)) (node (lf 1646665) (lf 927840484922605620) (lf 1646665) (lf 1646665)) (node (lf 2040037) (lf 1099008059235991560) (lf 2040037) (lf 2040037)) (node (lf 3244301) (lf 990902974870536248) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2885787659) (lf 3244363) (lf 134154512400466) (lf 2885787659)) (node (lf 133602945179827) (lf 7084360451406527102992) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 14966423564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 945837291111497748) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570256915) (lf 3441023) (lf 5570256915) (lf 5570256915)) (node (lf 33539064487963) (lf 963856087936303132) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626206978123) (lf 1098983324385181746) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710125068344) (lf 945863679390810148) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14698373275) (lf 13825761358) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 136352864600136) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892581) (lf 9932275720) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 8707746001783609655338) (lf 974959) (lf 974959))) (node (node (lf 10805813393) (lf 105564055699520) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 8043645209526441345082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 9395552268) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 107764756545596) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3359023) (lf 108864805060676) (lf 155659)) (node (lf 10847144912192639614982) (lf 113262784577614) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132458688525) (lf 7896125307828606435400) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104127590605) (lf 103363488743436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321394720907) (lf 3178845) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412517) (lf 9298140877041540218896) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 14966489108) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 9002893894868871446548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537312403) (lf 1080971122617221136) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 13153894463) (lf 6241869909) (lf 6241869909)) (node (lf 16846315739) (lf 1098997064119549988) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 16913031292) (lf 103914654638229) (lf 103914654638229)) (node (lf 97926090784102505085681668) (lf 138552827412566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 103358120001544) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 8707755013380910923826) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3391803) (lf 8707836088069808390212) (lf 872488965)) (node (lf 1433647) (lf 1080981571400237142) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 1117004865827668044) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194347) (lf 8117477196528920117260) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3342701) (lf 5301739535) (lf 5301739535)) (node (lf 103366241173652) (lf 6862999529118679597084) (lf 103366241173652) (lf 103366241173652)) (node (lf 12618104419557713690646) (lf 107764957872164) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1135043461982863540) (lf 103358119854116) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12282159251) (lf 963877533110681628) (lf 12282159251) (lf 12282159251)) (node (lf 103916399665309) (lf 113261912113206) (lf 103916399665309) (lf 103916399665309)) (node (lf 51132995575837) (lf 1099000917913403462) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792886373586534460) (lf 1098981670956531750) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270359) (lf 1080971125033140276) (lf 270359) (lf 270359)) (node (lf 118211393167559) (lf 837768492375031860) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 14093533192) (lf 16040911047) (lf 16040911047)) (node (lf 3195139) (lf 972880879511109688) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 115462277578826) (lf 2617319431)) (node (lf 1974417) (lf 100065222246416) (lf 1974417) (lf 1974417)) (node (lf 131405532717199) (lf 115461539381256) (lf 131405532717199) (lf 131405532717199)) (node (lf 202318730371180) (lf 81367618846740) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 10035172900632860393480) (lf 3539321) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135252682399922) (lf 8043645193033766928412) (lf 135252682399922) (lf 135252682399922)) (node (lf 8120901719) (lf 990896932791222314) (lf 8120901719) (lf 8120901719)) (node (lf 16577781943) (lf 458788) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 12482797626) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 113262583201856) (lf 516151) (lf 516151)) (node (lf 193522637176920) (lf 1062972122102333528) (lf 193522637176920) (lf 193522637176920)) (node (lf 139104127525053) (lf 7305712387385840779306) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564823) (lf 918841538850160698) (lf 1564823) (lf 1564823)) (node (lf 48933166948361) (lf 8043618185729653817398) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974473) (lf 7748299120674179547148) (lf 1974473) (lf 1974473)) (node (lf 3457297) (lf 14764703800) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597722763) (lf 3359055) (lf 129757136912476) (lf 9597722763)) (node (lf 133603213631667) (lf 9297969740255699828752) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970752647314) (lf 1062972117002059788) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 7305712375291212873748) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 107215269134371) (lf 12013707411) (lf 12013707411)) (node (lf 67623924949035) (lf 1134992876326518812) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765561280206010400794) (lf 122608700391480) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018101) (lf 1098986069003108388) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537050976269) (lf 688195) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 117661435084876) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876131) (lf 1098959680723648520) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 129753781469226) (lf 2105583) (lf 2105583))) (node (node (lf 1335331) (lf 981890282822516800) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 1116994970223018042) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 801717703244398604) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 9002893916859104002108) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 8707773037675025088580) (lf 1204357)) (node (lf 10994736881380318601250) (lf 1080977173353726030) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928551661581) (lf 927851480038883400) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416012) (lf 7305793435686459179020) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 112709673787525) (lf 3440993) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524332597) (lf 102265050841116) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045589) (lf 1004421474092253204) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434528969722038816768052) (lf 111060607123476) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12147990677) (lf 10469531676) (lf 12147990677) (lf 12147990677)) (node (lf 33539064504349) (lf 112162266251316) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294605) (lf 1004418178778546244) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846119099) (lf 891806189405683750) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719763613) (lf 107214061338670) (lf 121508719763613) (lf 121508719763613)) (node (lf 112713432342661) (lf 138554572243056) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876165) (lf 12616957960) (lf 1876165) (lf 1876165)) (node (lf 1056881) (lf 115460666966066) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 9003074065242245660740) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 1080983770423492698) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464460) (lf 981897974504915022) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943823) (lf 118756651761676) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3457393) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675319574676) (lf 7600869292068403839004) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804250415303) (lf 122609640030244) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 118753161691172) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 1135014318951071772) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472885) (lf 131953610063926) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053766861) (lf 14966997074) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067180253) (lf 1098986069003108390) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 188431) (lf 864791194952532022) (lf 188431) (lf 188431)) (node (lf 118210990497927) (lf 7600923348458071916596) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974503) (lf 16375513096) (lf 1974503) (lf 1974503)) (node (lf 3318163) (lf 945863679390810168) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 134153975529546) (lf 13355901063)) (node (lf 32439284441139) (lf 112159850332176) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998050958) (lf 122604942032908) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952557) (lf 9932406804) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 7527172387765978988572) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 122607492333618) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393785) (lf 134148203675684) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537361555) (lf 12885450816) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 131954281152576) (lf 1564855) (lf 1564855)) (node (lf 193522637144096) (lf 76968229961736) (lf 193522637144096) (lf 193522637144096)) (node (lf 9445872513899808129212) (lf 9002812842170206535722) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1318945) (lf 963872585778118714) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 8855301946572114755638) (lf 14564270279) (lf 14564270279)) (node (lf 7315742795) (lf 882782497342259212) (lf 7315742795) (lf 7315742795)) (node (lf 3277077) (lf 990907372917112888) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11476787339) (lf 3539279) (lf 8707836095766389784658) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 7084387473004291375120) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610195) (lf 860285395295158292) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 882786895388934164) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 9664225296) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 100067235512366) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439131) (lf 120959097602104) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284696) (lf 1062960569982205988) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85835946946058649289785356) (lf 14631067738) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 138552156323916) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 294920) (lf 1892515) (lf 1892515)) (node (lf 2056431) (lf 882803388063350834) (lf 2056431) (lf 2056431))) (node (node (lf 417827) (lf 1116999922857476160) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 9150485886046581620800) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930661) (lf 97865930522636) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260709) (lf 9002920938456868274236) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 120959433146436) (lf 1204359)) (node (lf 129205167055019) (lf 117660831105108) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871749) (lf 1117002666804412488) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211051) (lf 7969876222341210996748) (lf 7584211051) (lf 7584211051))) (node (node (lf 7526974222789667537028) (lf 3539297) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538661720085) (lf 113260167282716) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400518164) (lf 1099000914557960212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641320629) (lf 129752305074196) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 878301993364799516) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 119858847760436) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 1062957277017636932) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 11945787430) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730829) (lf 878301994975412276) (lf 121508719730829) (lf 121508719730829)) (node (lf 1026930679425286276) (lf 810743596075876398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 945863679390810120) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 134152364916786) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 118760544075846) (lf 4630683653)) (node (lf 131403384971407) (lf 1135043458626453624) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556295) (lf 1135039055815114836) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 8117513225325939146764) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3178869) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796951) (lf 7084369465202851627036) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191327264458147414166) (lf 122609640030246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 882803388063301668) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757994446996) (lf 13087653934) (lf 118757994446996) (lf 118757994446996)) (node (lf 1135012671898730676) (lf 112162668904506) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 138553297944780) (lf 15839518828) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304224719069) (lf 14496235558) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319055) (lf 107214598209590) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 7600959377255090946100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712081637) (lf 1062968266563715080) (lf 16712081637) (lf 16712081637)) (node (lf 3211529) (lf 1098986069003108408) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205138888510980100) (lf 3375433) (lf 9003074068540780544074) (lf 9740205138888510980100)) (node (lf 92487031301390908245950482) (lf 131951059927056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618231379) (lf 860290892316508172) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 1062930883167944724) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058262908980) (lf 8043699236229295472668) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 16711885001) (lf 1004410480989077554) (lf 16711885001) (lf 16711885001)) (node (lf 13872528070710259515448) (lf 1098981670956531748) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627475) (lf 13690830883) (lf 12550627475) (lf 12550627475)) (node (lf 70922862534689) (lf 13422461000) (lf 70922862534689) (lf 70922862534689)) (node (lf 876647) (lf 81366276538376) (lf 876647) (lf 876647)) (node (lf 1056887) (lf 11408965674) (lf 1056887) (lf 1056887))) (node (node (lf 4362346513) (lf 1135014320964337722) (lf 4362346513) (lf 4362346513)) (node (lf 50033081294923) (lf 8855401025763917086774) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 1062926485121433612) (lf 16040960235) (lf 16040960235)) (node (lf 3391773) (lf 1062970465587003448) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624500363) (lf 3391829) (lf 9003074072938827055186) (lf 13624500363)) (node (lf 33538930286643) (lf 9298023783451228373008) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995624981) (lf 860290892853379092) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867123) (lf 1098959680723943444) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 878301992559493136) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 112161863598126) (lf 138001394393259) (lf 138001394393259)) (node (lf 120410684874907) (lf 134155384815672) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 15838576676) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 16107462768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 14362001492) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 107756703236104) (lf 1990851) (lf 1990851)) (node (lf 2023647) (lf 1098976173398360114) (lf 2023647) (lf 2023647))) (node (node (lf 1315106070263537698) (lf 109964249694280) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 8634004080183119200394) (lf 981890277923520576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144652) (lf 882782497342423052) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211559) (lf 129754989428796) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 9002983988851651575868) (lf 90119)) (node (lf 56628540137479) (lf 963882483530252364) (lf 56628540137479) (lf 56628540137479)) (node (lf 59928551710789) (lf 9150666030031676768320) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 1098955282677432332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143965709) (lf 3539287) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834773) (lf 1116971880478834704) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672078421) (lf 1004411578487455764) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867061) (lf 7748515297854340235284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645083369476) (lf 107212048072720) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150620029082) (lf 131953073193006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 891820491177246788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 1098993765584617508) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 16912449571) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042086981) (lf 119861129461846) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 11945787400) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 8707746006181656166450) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3277113) (lf 8707809066472044118084) (lf 1597587)) (node (lf 1053937981793255562) (lf 136352529055828) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306960629957) (lf 963882476215369804) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927759) (lf 8707754992490189996044) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 3178861) (lf 1171471) (lf 1171471)) (node (lf 134702859460787) (lf 136349911810076) (lf 134702859460787) (lf 134702859460787)) (node (lf 12618104419557713788998) (lf 12818251812) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139104664461493) (lf 8117540251321749930004) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237127) (lf 927848736091652124) (lf 1237127) (lf 1237127)) (node (lf 106115557187765) (lf 105565330604086) (lf 106115557187765) (lf 106115557187765)) (node (lf 6241755165) (lf 14966898758) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419804) (lf 12616957990) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414155484147122316) (lf 107214463991860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 819754093865517108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958119) (lf 13288128520) (lf 1958119) (lf 1958119)) (node (lf 1157563659344281792) (lf 882808885621522488) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 107762072780933) (lf 3195205) (lf 8707854103567829532742) (lf 107762072780933)) (node (lf 12953444497) (lf 9297861653864642740240) (lf 12953444497) (lf 12953444497)) (node (lf 1504262753983447054) (lf 107764957872136) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 202317723713644) (lf 9003001976861882023948) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 8855274910680699322396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 882810541734133802) (lf 5973401685) (lf 5973401685)) (node (lf 16577880279) (lf 103358120001572) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 12214362166) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 138550948364346) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 1098993770618060882) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 1062968266563715110) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564827) (lf 1116992774085738550) (lf 1564827) (lf 1564827)) (node (lf 48933166964805) (lf 963869282075836468) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876169) (lf 666609713080860684) (lf 1876169) (lf 1876169)) (node (lf 3293453) (lf 1062960569982206008) (lf 3293453) (lf 3293453)))) (node (node (node (lf 5033271307) (lf 3293515) (lf 120960775323736) (lf 5033271307)) (node (lf 102816485367955) (lf 7379508356586416799760) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970954113218) (lf 945860934504169484) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 1098959680723795988) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 3506559) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232307) (lf 981870486714220572) (lf 67624059232307) (lf 67624059232307)) (node (lf 51133398212635) (lf 1099000916571226162) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130805) (lf 972885277557686308) (lf 16712130805) (lf 16712130805))) (node (node (lf 8043618171440365453450) (lf 13826023502) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 138551887888456) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925349) (lf 945837291111350280) (lf 1925349) (lf 1925349)) (node (lf 14093889000144529899582) (lf 108863060230186) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12953329821) (lf 107215269298240) (lf 12953329821) (lf 12953329821)) (node (lf 120410416455883) (lf 8855301948771138011194) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 1062926485121449996) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 7969876248729490063420) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 8707755023276515573828) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 963883583041880142) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 8043699260418551283784) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167116) (lf 7969840193544191967244) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112709673787531) (lf 3318163) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412501) (lf 95667980976156) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 945860935041040404) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187077582389332) (lf 108861583835156) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12147925139) (lf 1135014318145765392) (lf 12147925139) (lf 12147925139)) (node (lf 35738222026805) (lf 102266661453876) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241869901) (lf 13154902084) (lf 6241869901) (lf 6241869901)) (node (lf 16846315707) (lf 1098999263142838308) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 878300895061114926) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 131956025983066) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 107756703383560) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 9002902918560800620594) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 9002983993249698086980) (lf 1409359877)) (node (lf 25841409253391) (lf 1117010366271782998) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 1135019264605585484) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194343) (lf 8707773006888699510796) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239499) (lf 3285391) (lf 3154239499) (lf 3154239499)) (node (lf 134153036538034) (lf 7084360458003596869660) (lf 134153036538034) (lf 134153036538034)) (node (lf 119311441748167) (lf 122608700391460) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117027414004498612) (lf 107756703236132) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429642899) (lf 981874339434151964) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021045) (lf 12214501430) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718556701) (lf 13557555274) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 13153894438) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 1135014320561684532) (lf 270351) (lf 270351)) (node (lf 127007486189767) (lf 9297996781644673400884) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 14496235528) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 1098981670956531768) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 118760812511306) (lf 4764803079)) (node (lf 16174817425) (lf 102264245534736) (lf 16174817425) (lf 16174817425)) (node (lf 131405532684431) (lf 134153237331976) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194349) (lf 846758097832935444) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784716) (lf 3187075) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1107989974220161174) (lf 8855301932278463594524) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426882121) (lf 1098983323848310826) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 118753161838628) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644179) (lf 13087752250) (lf 3959644179) (lf 3959644179)) (node (lf 516143) (lf 12885590080) (lf 516143) (lf 516143)) (node (lf 193520221224992) (lf 1098999268176199772) (lf 193520221224992) (lf 193520221224992)) (node (lf 9445872513900345131228) (lf 97867943788586) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826967) (lf 927843788759089210) (lf 1826967) (lf 1826967)) (node (lf 1477229061188665412) (lf 7379562420672666271798) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2040009) (lf 9002677717688710758412) (lf 2040009) (lf 2040009)) (node (lf 3490065) (lf 15838576696) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10403029131) (lf 3440975) (lf 134155183489116) (lf 10403029131)) (node (lf 133602945163411) (lf 7084369458605781860368) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056095482002) (lf 1098983321835044876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 97866467393556) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 13086916643) (lf 14161191059) (lf 14161191059)) (node (lf 67623924883483) (lf 9298140883638609985564) (lf 67623924883483) (lf 67623924883483)) (node (lf 12765696388745191374874) (lf 111063492804664) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141303956283609) (lf 13288128548) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51129237020685) (lf 1597524) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 119860458373196) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 97859890610184) (lf 1925351) (lf 1925351)) (node (lf 2105567) (lf 134151828045866) (lf 2105567) (lf 2105567))) (node (node (lf 303139) (lf 981891934036115520) (lf 303139) (lf 303139)) (node (lf 120410282221707) (lf 9298239979323086733370) (lf 120410282221707) (lf 120410282221707)) (node (lf 9224444023324234301610) (lf 6936777489418304241676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178789) (lf 108864268189756) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 9002920942854914785348) (lf 1335429)) (node (lf 10994736874783047434250) (lf 1135020366734786638) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625468941) (lf 963880277192114248) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135037413930598604) (lf 7453367388276404027404) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112710479126669) (lf 3473761) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638464533) (lf 105563585773596) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 990896931314827284) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 115458653700116) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12147925125) (lf 13087506460) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860085) (lf 113261777895476) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605909) (lf 972885284470063172) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 11408850982) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 963877534318641198) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026932878649893058) (lf 138555109113976) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 990895278289027080) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 118759201898546) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 111063962566726) (lf 2483134469)) (node (lf 11745452175) (lf 1135026965952036954) (lf 11745452175) (lf 11745452175)) (node (lf 8707854107422429315212) (lf 981902372551442516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 120955675049996) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3482023) (lf 9731956871) (lf 9731956871)) (node (lf 134153036538004) (lf 810733700471226396) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311441649815) (lf 129757338239012) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 11408850980) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860629) (lf 11677319203) (lf 14563860629) (lf 14563860629)) (node (lf 139101174472861) (lf 136351656640566) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510733389981) (lf 14967046232) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105067180221) (lf 13288128550) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10551816850932691550222) (lf 918841538581725238) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 127008023109831) (lf 864790090139303988) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711999689) (lf 972892974139195400) (lf 16711999689) (lf 16711999689)) (node (lf 3326211) (lf 972885277557686328) (lf 3326211) (lf 3326211)))) (node (node (node (lf 108861718642823) (lf 3260743) (lf 8117513259410799607882) (lf 108861718642823)) (node (lf 32439284424723) (lf 9664364560) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071978770998018190) (lf 860285394758287372) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974509) (lf 945837291111481364) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023607) (lf 900805693018800156) (lf 66524816023607) (lf 66524816023607)) (node (lf 136903762043081) (lf 860290894866645042) (lf 136903762043081) (lf 136903762043081)) (node (lf 70926621122617) (lf 12616957988) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537361547) (lf 13087801408) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 136352327729216) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 882782497342062600) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 846770192461004842) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214830097) (lf 963877535123947578) (lf 2214830097) (lf 2214830097)) (node (lf 14564270277) (lf 900819986669961270) (lf 14564270277) (lf 14564270277)) (node (lf 7315742763) (lf 909804095509135372) (lf 7315742763) (lf 7315742763)) (node (lf 3293461) (lf 1062964968028782648) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13624270987) (lf 3162451) (lf 9002984000946279481426) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 9297996761853464100880) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48933972369429) (lf 1004400583371014164) (lf 48933972369429) (lf 48933972369429)) (node (lf 16309182643) (lf 9932570644) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 13087408144) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 102266258800686) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 129755190755384) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 14093533220) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 14630469699) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 13825114190) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 115454224138248) (lf 1990891) (lf 1990891)) (node (lf 2056415) (lf 11945836594) (lf 2056415) (lf 2056415))) (node (node (lf 1400995) (lf 1135014321366990912) (lf 1400995) (lf 1400995)) (node (lf 129206509461643) (lf 9298059838636526469184) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930637) (lf 7969795157547918180364) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309861) (lf 115461338054716) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 129755526299716) (lf 1335431)) (node (lf 129204361715851) (lf 119857706909780) (lf 129204361715851) (lf 129204361715851)) (node (lf 112713566560397) (lf 1135017065582329928) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 8117450174931155845132) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 3162467) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524299813) (lf 10469670940) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761367) (lf 14965588004) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 134150351650836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838659603) (lf 864780749122306076) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311901) (lf 131953475846196) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241820749) (lf 1062972120760156228) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366109) (lf 103358120001574) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6936696433977169445004) (lf 878304193998700596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026932878448541828) (lf 981880382318870574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 972885277557686280) (lf 7449927751) (lf 7449927751)) (node (lf 17249050817) (lf 7969939293626715226162) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 120959567364166) (lf 4630814725)) (node (lf 1071961176664260750) (lf 85771570872336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 43435743043599) (lf 9150566962934502342742) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 9002956940865608237068) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3277173) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 819740899725983772) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 134155384815654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130803) (lf 891810587452260388) (lf 16712130803) (lf 16712130803))) (node (node (lf 118757994446996) (lf 12080930868) (lf 118757994446996) (lf 118757994446996)) (node (lf 9298023808194401697948) (lf 12482936890) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 121510666272924) (lf 16376127604) (lf 121510666272924) (lf 121510666272924)) (node (lf 141304224719037) (lf 14764703782) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564833) (lf 963870386754863158) (lf 1564833) (lf 1564833)) (node (lf 8486430125394151096454) (lf 900818887158333492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175112393) (lf 1098997064119549960) (lf 16175112393) (lf 16175112393)) (node (lf 3293449) (lf 13288128568) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188989884648439812) (lf 3490121) (lf 118761349382226) (lf 1188989884648439812)) (node (lf 92487031319405306755432466) (lf 136349106503696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 47834460741651) (lf 882810539720867852) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679251) (lf 1098959680723779604) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058732695604) (lf 9150503880653881835548) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 136354006221000) (lf 12819251250) (lf 136354006221000) (lf 136354006221000)) (node (lf 113643749955258445950812216) (lf 891820483057057828) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111123) (lf 13691543628) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 117661166649416) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942183) (lf 801722100888010760) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 103365502009386) (lf 1056879) (lf 1056879))) (node (node (lf 270353) (lf 900827140743299136) (lf 270353) (lf 270353)) (node (lf 58829979639883) (lf 9150548930943806783542) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 1098955282677268492) (lf 16846266603) (lf 16846266603)) (node (lf 3440925) (lf 1098999263142838328) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7453250302387237781643) (lf 3424597) (lf 8707854113463434182744) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 7527172381168909221904) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 1004406080929234964) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159701) (lf 103364025614356) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 29139004465171) (lf 878304191582781456) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816351084699) (lf 113261375242286) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855771) (lf 882810542942093372) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 16375513124) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 16107044931) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 14630469716) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 311304) (lf 1990819) (lf 1990819)) (node (lf 2023615) (lf 103366038880306) (lf 2023615) (lf 2023615))) (node (node (lf 1315106069256880132) (lf 963880284506996808) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058123378647646346) (lf 1116998268757901376) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788193594314408012) (lf 909804095509299212) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309863) (lf 134153036005436) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p34833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc401e81070fb20e42235c67708d53cd68d18aa68767152436583b30981399e7338f4509023cd2800ce83200212047f6446b81f211aa56fc5230a3e2b7a8d4c7990aa2440c1b251a7829a117427651a586fa17b42c051a396ae0c445a251a1808242ea864c04321910c1e1a98306a33f06e40e1813a9017175c0328563042e229441a880a873f106c1cf519d8382073c09d519ba32a078c0e181a2a33303bc23651978a8e1524233425d83ea09728cac1e302752fb65758bed06222ffa8c9c37f01de11aa8c8c70b060d396e8c88e5708f2396a8c8c49309023c0a87ac79d21e9463e3cf836ca31b0dfc23547bf911e1efa8c5c1e9028546261bd83d50b560efa859c35103d60cd41b6480da16620328c3c0ab04691ee62d186630586158c10687b911490c261a98308a30b0d4c3858308a30705640d251818bda01f41144e458f0e1a1c3944e2f8c7618dc2c0438d86e20e32716c1f300ca086270bce171c5a387c2038e449c5b385c71684051c4138b62058e179c5e38b42088e16a2ff04ac25f517d86a619a4336830aa2f710342049030a2f300e48b851778372070c09e517586a619a43368304a2e707cc0358218a2e3161c1c94803882a161c2eb837103e6019401c821910060e4a426c88f109945be0dc81c3028545b6070803b0546120c86290c1a182041a3ebc88f0fad45ae32c86530f0945a62cb87490d5536e63a586ac8fb3213c41a87d89b4336e46e1847f1b41459e0808178a2cb134c2a851638f3e1d528b0c7950c46457e44b915d916e22d4325515b8c460d3c0558232a2b31e341b151578f2a154a8aac5850e4218028a9c5890bae07cc03290db042e454643c87eea29f448c3cd8784a29b0dec2a585490785452e11f8077018a0ff28a4c06b042d20564678814a28f07a48a2c0bb01b105160a2901f0b1641c20a2c5850b0e40820a0c14103760512237c0f908dd0b1e1a682c6a28700cc1c7805b80b6211e3de8846a28300cc0168e18a2030d24880513f80660e3a89ec1f303ea3d3a137c029214209bc167513ba036105471a513980e60fea89bc15b02ae0fea89ac8e1101944ce0df81d101b144c62a98177225f224c896c8d70fb944ae0f591298256050a893c7950c42111c892c64b216621b2891c7070e0a1602052c5e50c7d028605080130149448603983fca227447c80f91132021447e88f8409080e38e288fd053082a38aa88ec5e907fa0fe4011870d0b01446e6cd91199b66101c6d451178366033a88ac7090a721d52889c40f080e386222ac54b018a1152888c07307fd443e6cd8db3082a3562886d10d203e104c71c510d8822105c70c510b9c6e41b420a901ca21316442f08612a20f078488091058aa6440e41f889991362262880c1e106cd43fe02080e9005143f609490fb83d6050a87cc70302a60bc287bc3530e2643d63168784a1e7151c1a987150f0906a633b80f904e9069e0d381b90351437e2b190df0c010ea62d28051075143c60ff90ef80ba43b63f887bd91a21ef2875c041032e046a874c04f00bd439e3ce874ea1cb22a43f950e38e3e105c30050e18f56211286fc8a7119e227a86ec71f092a1a5a86dc1ef006e080286cc5d70bf9435e0f1813ea1ab026c0c0818b03a5212642488a9918a22a2866c29f0e421a5a401d0cd1005434e0f181eb06751ed642687b521a31fdc0ff50cf8d9e04d416750cd919e21121cec02500260e72865c58b007a125c1c950c988520e7a32ac6550c9e1e12863c6750e2a09da862c58d05460802861c1db036e15443f388e1112143063fa87d5915e1f52430c08b10c2233c3e150bf8dce1bb43c250bd8e12141285dc071013542e637586f30f09180e1be90b88bff180c2ac85fea17317b403e83fc81d70de41eb839c800b001400190b881d303ac07481d288ab18f422a47598a9618f422c439986f20e623abc7570ed21d6284cc1f90552426285cc66104b942de094813a9003152c22a47b98f72200242cc88f10b142d63b3864b11be42ce47088b0a163233c430485186f20e7a3d5c7ab10a142a61bc90a890f3233c40148638042046a3d7c7af10c5214e09581d28f631ec443c47af8f5e214a857c379073942b63008861119e229a855c7890c951ff646887fca153166c1cf50a7806200b46ec50a581da046a433c7b510cd20663fe88d110091fee46787fa900f20644628806a14703bc08d40d381a61f3644b8619916e1f32097c12f026600a230ac6190ace1852850c131025a00a284fc127024a00a284ec70902b6141284dc0ab01a12a1e2a383e708a91ace41588e111a50d961a483648d5b1acc2b486ac95072a1c2668a82a13303b43368274a12f06ec0e181a4a12b078c0948142a127055c0ad83fea1231dbc3b6837b06fa1162847d08f1f8e10547d8508f881e10247dd4fe3882a3f8a846c1bd038a0692845c49108f23f620ffc1ef03fd3ae675c908d21154226844908f04fa0a44760508f9efe09fc76b508da11a3b7413f8f829d733ae414a827d05223b12846c28305323aea845d08b1d734234144829f1d71423676a82851ef9422e7638f73051a3eba844cf771d9a0a147d44c3f89a6131c61f50878086421a6e3c0410235354e83f8d53005a00c46e34d53a0fe357401b8d52a0ff00bc01a803b1aa939067208e43082641fa720c41508223902843c41f073d) (ReplayFast.packedGroup 6 0x483290bc0ab242d48ee020809ca42f0d9490b80cea437486c45d8648a47322243ed52378fca237291ac10d005148ce09482d0a3df47bc2a952318b320e5a917c78d06c948b60ad8506a457071406c52298dfa13c2913c3e70a0d48962c49223a1b648868728600a43f44d4119521d9172192a326c1650e2a141a323c64d0ebe191a90dc1d924331e5c1b252178f9e20fa90ac79906c9484e897817aa423226440851058f3244141b2520f803608a2906c0ad0889482e03980a2a41305ec8978552a40f1c2428352058c420e8c22348bb908222ea901d1ff0aa947060a686fd23814806310864aa3ff226445c51fd828e074a8fdc62b046945b68b6864aa3f31bf427751f78c42190a8fac4091dc547ce44a8885095547c60e58142a3df1cac8f6c8bf112547ae8f391b58f9a03428d9c43908660f9c2a051ab914222428c3c07500fa20028bdc7b30fd5034e06991e6a2f306dc4525171819e19248b6c7d1117545961d684c0a2b302b4068514b8f1614a42a85149916a19228a1c831113944fe10782f2a26303e433b8276a23b004400e811aa21b1ca42c2872aa1ab010486a480b83e6202a137c35504dd06b635b81aca217134c8d947b983e21ee2883c1db226143d61b89142a1e30df48a550e3806243c286ec4d32369433673291aaa18b1e448b2509b8b0a4372474c58d2199239e2c290e291cb0d2488348e3a21a442a470c40f22f5235e20a917891ab1c1c87a439f86fa0e7a468c34f230d233e1a49158919707bc8b648c586e245c245bc371227d226e2ed9148911f00ec862487386fa44720fdc1ef03f50d9e1a4836684670d3c119421583e6085210cc1f30431085e0f9821687cb0dd41f2484383ba426a106c1f10419082e0f8820a841307c41044235869e08d21f0c37507c107f60f781fc840307bc100425f83ea097a12dc1f504b50d8e1a4836286c30d241b0435f86920d7a1c7c371071d0e2e1b8838a87270dc41c9446186ee11821d3c373074d0eae1b983aa88cb0ddc23247e790861f9a420c843108120c642188309027210c40947d190861f420dbc89b036d1f8e44d87e290bf226c43947cf91361f3a41ac89b10bd003e41a800e8ff320d43fc47c1906a1f0240ec83510391ece44787b28f8f223c3e3487b911e21ea45ac8b7116921c645b887090ff232c43f48859196221245fc8d711a9222e46b888a90fb235c43e486b91ae21aa416c8d71059228647088a08f6f23843db488991c22222440c8e1110121b6470886c90572384415481f91c2207a457c8af117d20ce4578832904f22bc4134865918a21923e2c8c50f8920964688824913f233c44f47a9919e1ea243bc8cf10ed1d9e474876691bf238c3b348a591ce1d9a451c8e50ecd228646f87668ac722842b1489f913e158a3f6c8a50ac51fae4518562836f1fac0db47e98fd206da3f3c7ed036d1ede3f381b6801f1edc00747b38f66003a3d6c7ad001d1ea63d4800e8fbb076c2a9889311ae1f740a5817911aa1bfc394889111c220ac14782f0a3d3011442842f186960bc2179c34b05e50f8e1ba83e288c70ddc23151dd83ee4772798c1e11e6146f61a991bca17b151c85e518f86a2463a864c379219145fe2a4917ea34b07dc8d2519186a646428ccc37f2331479e0ef9156a2031e6488051738bb645ca89bc37d226d44e61be913888df19dc237511186fa4442865c3712195436e2c490daa18f07e486350f9869643e2890c37d22410ea61b983a8a3cb1654075509d8a72427211fc357047d11662a58458844707dc111422783ee089a112c1f70449421e1be908687370de41cd45018a8e14021cbc379072d10061be840087f70df41fd43f986fa0fe2229c54b08a511462a5845088af152c22b42cd86aa0b32168c35505a1119e1bf846686170d4c185430586a60c12181c353060508a60fb822884e307e4138427583f209d2234c37f08d10f061bd83c08987152426144c18a92130225fc549097d0b2e1aa82ca859f0d54167427983f209e2139c1f904e509de0fc8276845707dc11543c386f60f0a1dfc37b077d0eee1bd83ba877b0dec1de43fd86fa0ff21ffc37d07fd11b61bf846c8977152425d44bd8a9212f21b6c35106d914262a385088a0b151c28245038a8e140a283c5470a0d424e1be9092a3a313648e8519786fe465a8c0c1f7230106a60fc81a8a19f0d5486750a9808a42a28f1c5930d5547862b886aa9043232c41051df8722399e42688c09cc7398c73351dd846e01d411351db8fae23028ecc1f90e161c1413c51d7818202f4014439186e20e428eac3550d8a04a41674f318f321542732ce6508ea123c2458e869d130c448e94e659cca120c23f8e889ccb3a8424b902288d70dfc2354e639cc6399424b8f309cc7120c23f8e62a3a7148c8d451d182560eca8e7c1d9062247360a58178a397120c81241ad8f22470c22e88891116238446b8891110645940d684aaa3931e442698523235a471e0ed91c5913a05e43f2c8430fc946a60f091a8a387054c38191c188ba13ba8dfc1e9027546f638583049cb7396c7728e5108fa3ba28ddc54909bd46e6317862d0b0146de1aa8129059546d60ed852323671e448b291b18db646be44a88c9919623228d6c1db0a461542718c407082a38c28d5ce8d205e11dc81451a39d5240cc240907a9e8b1dac3b9874e8fb3)) (q (ReplayFast.packedGroup 6 0x3aa9efc299054631e2692c3c91a494f7637885d09a8f03841a9835526fa09e43368d46a7b701940338cc72766342a9ecc2990401016e019805b07214ebe01993aea7af15bc30b53d58f7e43a29e9c56f0c1d4f4615b93cb055d4f3e2cb86a90aee183a9e6c5650ade184a9e5c35306aa4f260768278a78f15dc30b53c58b2e1d1c35453c380764c9a9e0c5770d554efe3a486b0a77b0d4c1aa8d2126d2336a9ddc07104554ee69d381fea76f019404453b58ff207fa9d9c35306ae4ec62f6807d04554ebe42787c100bd4eb699f909aa757176c1f048578f521fbc10047b18f62215a9d4c58d051a08029d3d0ed00bd4e9687681fea74702cc0db47b38f661fda9d0c5e12221492e9258392a73f1fe4100539d8bfa22b43fc81fca73716548f4539989e644429cbc06b0bb60f8a9cac6570c294e4e0ce835306a24e463a58340a71f166c864538d86322ce29c5c7f5115e1a429c4c42b10a14e1e1eb8396a70b19ac35453838076041a9c0c3d726ff16541cb537d86a60d549bdc0f90cee09e29bcc5e10c1d4dde0218850a3cb01148f25375915217ea3e2c1fb0f8a02229b9c42b0735000600080030432201c12f537189e6150a9b7c1cd037e04ea9b6c35306ae4d6a8edc35306ae496240dc66101be476c12e93451035476e16b810723b61a529b5c19706754da63368272975f0c445d7536780ca022a9b2c2e326c7175c71647c58f8a1fca9b0c66b25254d7e0cc8dc6a6bb19ac3a386b0955b2abc556831315754d6e0388222a6b316642138396a6ab07340df935507ae050a9abc03b268d4d562ca81cd037e4cea9a9c35706a209429a8c4af23254d3e25783d5269b16ac1e0534b8cca039c2305349839a06fc0a15347a18208029a2c7d7020d4d0e10093418d2a4cfe45787f4a67b198434a533ba15e011409d53398cd646628f9c493090247cc79853378c4619225f1c34b0dfe22825d5cbe317620c4c5d54be3862e0c745f1526d8cea49b2395c6ff0e5509ae73b8fd105463b3207dc26b01f619ac1595335807607ea999c6b7099e1b6a998c6230c951f4e3e98106a4e302cc938532f8a221bf43c581db24be0c8495d532d80ee01b421952c783be02b49638554a657025c0f281a4a65300c42c68299264f017c992d0ed04010e36026803300be211c1c6532382ca1c5428252bd8f164af2990c0b5016e00a298fc14b263b1bfc178531b8f1614442a953198a1e0f7482853178f324c52944c1df25114c560ef8554a6271fe43f653118b1e0e42987d1ed0e594c36980802884c742840148263059d4c2e45a87e0a1ff01c40fb90fea613076c0a685132427484c2a85307a60e2e442898aa8a60f14442948aa2a60b04d426153038dfa47ba82cc6b70dbd404e70b88e12026105482c530181ee03cc0e952ff8a4a149c2878aeea5fb06948c1815704513906720902aa5f71494293851f15d94be60ac832d033d4bde1a9815903a54bd60ac8308a5e7078c89452a1844e18d495052f18c7a399e06284568d1f399c34752ef88aa031431e92eda30208fa975c27b25823ae2974c365105a20e2973c07125c14b9612892e383ce0cdc8c752e18bc6089a93cc33124f148560f09214a5bf05648c84a7385a629ca96ec66d0d5d4b6e0a6851922cd4b660e291dd0611452629885f70f12076c92f914923dd4a160eb8789010e4a1293dc8a124f54b5604392d4a5af02b496ac1d724be4b4e3e680cea2e31e540ef91708fd31fa406752d1809a0832967c5eb04514b3637e872aa18f09dc86386770a094b2e3b986c90d9e464c28252c98ee6431c16752c7888a21c64388896a58b095487c52c391721922960c0ed04e14afe09584c0a57b154495dd1ed0e5147be3c591eea5730dfc1be8502a4af0fbc0b1850690df495c43752b78fce21d295ac1230d7a45e2959d23702f5452644b876322914ac6020809a8fbb14a43ee52af82564592956c253059d4aae0a684eea553071428352a78432013491ec7b3101103fe07f923ca4df0d4c93752a5a3da1542951c0b3041e49aa950c5ed10014a7e2d783c0a44f1c24913529d8762114a94dc243044d4a662b385770d5d4a5e0f181a2a52b221444a52938b261aba948c1b906d94a3e4458892a51b1174275528b86ca05ec3f1883ea51302b40675287a4920e428b8c621015a45c2942c5f724c54a0e09584c2a4b7052c92d5281901a192293fc15502ae00a292dc31924b549f633591928fd318643f4527b9162192293cc159230949de3b587730ea949d63638784a4e70f74938c62b088949be387830724db19c43c2526b8c5608ca934c1e72305499e41f88990aa949963898308a4c702ac3119170a45f0c7c9174629863218a2930c77b047d497e294925d8f16154a920c31f2481496e37f82f2a4b3178c11248538a92214a91ac1132469495e44284aca4ab486441e88b50c8d494e41e9201916a4802928c1e5012e4512927c1e12209480e9018648a49b010c1cc521b8f2e486a925c20124931fe44275247839604ea278c70307ba13c2922d0a105a1490e0598446a48307642949104a47f1c54284523d829205e2453c4cb07461aee35e8123095918a637f814b069614a43c581db1122224c415912d117e0bcc178817902f61cac394910d00ca175c33080df010e17f44538879102a227c10b825d0d7618a4450520d8c42) (q (ReplayFast.packedGroup 6 0xd4c1a88aab0212336c62f8c8100760a2c06f82591a2e0f9440e8d2110ae1fbc10085891a3a1bc43a4865718d60d0404b93ce90af32ec3fd881504ba157c106804d188d20762c6866104020974231c8150fdd0f96083833f99b632ec15d8cea84b313140e681bf027d04265558cb1020e32ec01f858f0212315c629828b01be316415d82010fde1fec40a825d0abe08340268c4282130d4c1a8810904b231d4249849719c20cfc67242598212163c01f846304b2124c2488479090a326c6478c930b2619ac37886af0d5209ec38b87491932175c2089221040109660848463061a32ec1a9835506a20964240848d092e0f946a78d431a96164c33586f10d5e1aa419c8cf505762c945938a93166e0bac0ec879325150f960ce939306a60d44159833a84b3325c9c982591936122c649847f191e163c01f8cbb040220743f7855d0b3a16948588c8507aa12bc1dd83c10876007423484e109e6322403583e4903b163c01f8371197607c4330828d08fe080464787ef113e174c2ed881d19111f560ec928a88c74db41a9835118e6124c24b8ccd199e0cfe0ce939082134db40848c7326da21dc660410999be042412c8b9d19760d4c1ab8b3f1602095c108885684b30a341458c9a821309640848c7519762e7415d8c788213163c01f8cbb06a60d4419f84630516037c5ce82bb19ee1d241a08169033a042467a87d5080a212c1c948578b1e00fc1b881f10406215a5cec355165d118e2c7803f06a60d446718749067a0d0413d819d19c21014925433f8b1e00fc2038393109e1fe4100827b05160cfc63e42599a5e09642318c9919c621de2c7803f0516080406f90c088c71d2466542598b1e00fc12c8c75173a1fbc3fb8877109a0e4c2018411192e06743a5854309c213cc64780e708c52e762c7803f03fd09662c7803f06e22e7419f8c7d0516080412c87ee98fb163c01f8ce108222eb63da8392867f0d4c1a8819d0e960cfa5cec58f007e09ec10087ef0fee21dc4268393080610445ce8cbb06aa338467a82bb165d2e760ce874b0a8613842798d3301c2337c231c66508c52aae5558d0084b332ec0f8835306aa0d5c5d38bad173a09641024aab9962041c0df81c718fa315c0cf8285055a32ec55582bb18b131f6658810719160ab40838cdb050a0d4c9b68c7d198d343e15d82dc99170ab46454ccb8b2e1094661c5e10c2d322e1a98c8b198631d41428bad05c6343a661c29d1631322e66f8cbb06aa0a146458d0f0902125c2498cc305762c32661cccb0b1e00fc1a98351198633dc2ea840704021fcc4548601161e33be1898b1099974fac6678ccb199a165c9ae4cc399864ecc6774d0fa6da31ca645c28506a631f61718b0e919b2104466481d88464e623f6c25f103a1fb2633c79306cd317618f8b469747159c5d0c5770d512aae1a9835506a22e845d183111555313e2c986a8820f041c6584c4d8cae184a2c1c7fb0415041e9be8253189a160c2c7858d0b12344c9de8d211a3a09ec154866d190200ec6a393350fee1f5c083847d08ee346c9e38d16989b4df462e8d0f007e31346278c6718a603842408c7d1a1e31746268c4f18a64df49dd8c66989f322c62753bb807e4eea63ecc7d268d33ee00a8021013d322e9be8c8b090234ca645c03f19f60a8c10087f70fae21348658c8b02d2042a9efc01b013d33ee01f8d4718fa08043fb87d7109a04241c981691917100c0504c7d86a60d5413d829704e619b467d4c4f98f24df4647803f189e31f414882010fea22bc6458c9b08fe197c4748c6b1931322e63e829106a60d54336827918d63264010801506ae0d449b68251013e31cc32084030bae4e72627d37d06a60d54627866d054e09ca627cc8f007e326c9ef847f04021fdc4268393080631ac64c80a10822067464b4c4d98ba322c65d8cf10192343c01f937d052e08043fb87d70f7e34fc9f793f5189e12046264c4f997600fc064829704021fdc3df8d3f109a1f5c62783929a8f036c6a34c4f88060a5c01f937d06a60d546268c4f01c219b4084827902d200549fbc02101454fd69be849727da31329f7ccbb007e032414b82010fee1efc69f8c42a78f1d1c37886a8a7770a8c9cfc201090603848604d3f809a0162681c2a3277931ae1ab83510cae094262ec35306aa42649e592c10aee09ec1528c5d18be34fc66381fd0fee1fcc3df88a9188e00c46818cff1a420d5c1a882510c82195c6358d1c9a0732ec0268c6f81920162102c2050426227a635c7210bae17ea62ec35506a64b0413d803f18ba230e9cf88c298bb00fc1aa835325820a9413d93cb0ad215dc32d909926fa340c6338c6f18ba11fc34b88e90e2e080463587f7109a0e4c20186169a8b15a49e34d3f86a60d5c9dd4d0386aa0d4c96082a504f64f2c2b485770cb642649be93ef27ea34fc23f84910d22340c6a187170e4235142168616a7eb1a5469f53ef86aa0d4c960827b007e08043fb884d0f7e0a949e585690cb615c484c93ef27ea0f1436985d10cae34fc68088e91a754fd61aa909926fa4fce699847f1a7d4fbe1aa909926fa32ec1c893ef27e3013402f53ef989a11fc62753ed81c2041a9d0c42527414fae1a983570bc64eea9f4c5d711cd4f9e27183e2a76b43942fe48ad8bfa4ed445653e580ce0f82000c2e300014f8e00890aea7c319ac8c640eb8b26) (ReplayFast.packedGroup 6 0x315aa62c14b239304048e44ef585463bd2a57c52924be44bc0bf4ef5892e492a3eec78b0fb93afe284854094df29bc16a8a64980b2b3c9848c049ca73bc4729828f1d7d3bae03794ae9bbb3bac6ee84091de94fde3c893f6a98714d43a754c19df23b8c1e68d74a97f059418554bd908e0182a5dccf51af552e6a5c8362a95b35d4a568ee2a97323343714d438d0e350c2aa54b782ca056c1a154b580aa12dc1e054b385ee09da9d9c011276552a677f82831d812cdea548b3705a62d5aa58c7bf101152be0c3809a9033206410548598ffe21641d4549f83c2527aa56c3c91ddd016e027805aa95700bc6b954a985aa0b6459354a7874612b2a52c0ed04e9528e0ce80a0a9433cc48818360a93f1e649338360a93b1c0c8d5549b96322e143438b82a933008404d53f789aa4fdc2aa54978d721b8a8d7d1af0aa952560ac8306a927108c8904ee1919222ca705ce0b063a0c3c5a34e0b96720c5c5ac4e099c16101c7044dd79bae3b842078dd49baf10542038dd69c2310247085491833221da82ec68d0d162e5a724d03520ba1024724548f81e209d29d2c03127494e762c4939c88c719942314c73806e31ca697d0ad1a5d47ce26391f290370a6c40d426f8afa09baa23c50d288d5036032940ca607144498153c3852e4f0a90bc1dd242d06b626681ac8fbb0c5c3ee50f186ae43c2a3fc48b28fd519e2d39466a8c3076ca30545983be5162925c58f2495523601b81fea857165ca1553eb80724faa9aec53b26b94e4601c9390a7470d3c9d1548b83d604ea939c0b324e513c60a984f0a20b077c88251c18a3247028d3c519234d52262c79488826304c41684b9d807e2e7298fc319263d48be0ec922ea4bf076c92f52278a6a489a46bc37111ad226e0f9889a911f07bc44743618f320d82859c79f216542762a3909ca91300fc1c75487867a0d140ac830aa90b010c20f920aa907163c249924aa90301942eb8216a8ff162c1e68390a8fb13cc1ff547b81d2046aa3cc3eb017e114aa3bc5a70b521e12687c27f1a1d51d635c82c6a8e7154c4388446a8e30a5c14d8d7aa8df15cc2b585d0a8db01541de546b838606ec0d054698bca1002a33c5dd0b2216027c7c5ad077d3a4e02981d29913322414582a31f3932266448e9e9cdb39b4146828b1d2539b673682a31f1d4e969d28058a8cb49b413b54638a9602ec0e954618a261542a2fc5ed00fa14ec29c83fea8bb18d42c0545b8eea2002a2cc0ab25a6479a472c79911c9515e0568621088d515633686a8a8a701ec27c83fea49700fc925545180e208a2a27c76d0eea1d3aa26c70b04c20cbc18381c30595512e0f3836ca89318849455447898e470c947854ea88b076c0bc544383be4c6aa20c1db02f550fe44e8841220150f6330825ca87719b43555439832e4682a1bc4dd0d5d50d62cb85e3285545a62cb91690e9215dc30853098f224c22a19c2f50685465e2a48547232e11a42b49431802a42baa17c41d273d50b601790e8a7c74f8c1de542b8e921842a14c1972561509e1e290aea84b120c34a54238a92152c1e883baa68f00ec0709346a84322a42fc541f8d461502a0ec1990a7d506e23f8d28a8331fec3dd541780e2089a9dfc597277d3366a0b827f05223362a0bcce9050a3352665c479080a332a993c031009a4c9a9b9c59900864dcaa0ac5470a9601cc2005413808642ba069c1df01a5504602693afa75e22daa07c275061550360b9808aa817197c34a50e3809a438a9bec5970e924df29ddc16927754f1e0cd8547278d355e2a38d56a813178c11454078a8e1d1c29e540583c21e641b391031e614ade95b8444a80703b413b54018bc618429ffd1ff0c914ff626e86aca7f719b407682a904ed4fe636d88c911450e9e02885a5074d4e260218599271145362a4854708d2465c00e857122994fde8d786e290c321841f153d78aca4f5a9fac42727df16648f453eb88120e4a576c54715da144c61d53e780fa17b420053cf8cda09da9e3c74b0a814eee38b8540a767006c04d539f8a8e152c1fd83f90026159c42853998a92151c237539385ea0cea5d6c03f17594e462098392a6fb19b4358526b816649aa9aec7770ede47a40cd90a90b321d4299ac1db22be154a982c7970c42077441ec83d06cd4a2e3ca915f23cd48ae02690f4907b457441e5151a74a0182868c7c121d143062a485471add42b633591969adf03bc234446f86fe11ba6abc74d033615026a7c5470a9617841fc472d8f161cb26a5caed1a8f144457348c18e2a059418448bd8b1622f44608815109a00141c84d43a35e1b7a699c32f232134be980918c9a3706e49154d1780a2082a67bc067081a4f9a67accf5051a0a3c6ae4cf59abe0a8c6b74ce58b560efa671c7c721a1338617a918099bf16349cf4c97992e0efa667c29f0401333638485009997138c6144cc18bc6184a64dc6cb0b0132662f683fe992f10ec63c4c938a7a056c2a24c8f82b61422645c00900bd32261468e6e98f3019c2ea8c78990b17541f04c7d8e161d4263cc40f07c131d62eb81ff22a238b2639d0c121b531ae09584bc98b31dcc3b58c578d4e1d42629c6cf2609310e03385d5081e42b41f04b9d806e00c46ab446381ce0a1412f846304012aae15492dc90ef01049fb811a90af1ff43f8481d89e6466212cc58f007e0802084ccb1020e)))) (q (q (ReplayFast.packedGroup 6 0x186c2d395850c7e1a8c05d91470dea555c0408425061a114ca5a813b28c603f40a381e1242a22ec41f8aa50fc605d2ae4c7970c89571e35186f4ab8b0f9c22948bb8f2e191445d9218ab870c445a155c185a254c4ae095bc97b31e4c1b3883b107e232444c86df1e621ae45609461235a2f62560cabf0a1a2b02ae0c08f012a4282adfc16703a5567e1888a92aa7b46f4a9e9190a61b1e0c3c0877b025e4c340e984bf0b5a03dc31f959f005156f60dd81cb01b156ee12695b98bba56caadbc13b2af6045c05155b58d6e129aad9c5910c2556c61bd837907b1423e8478278a287497c8a1925aa9af10247e154758b5a535a6a1c7911a8529f65218a7ca41309d42be909ea3db070c0e5807f213d4056a3a901383620bc253ac1df14e9385e34284d30a424af2470ce172026238420b8413202939168f68e4494eb021c2939208948b01441064a439486291418c8a7495a70c5418b8ad294870c4c18f8a42a0b3233482c55af853a3a7a739ce731ee60a2c76355ad83c21552ad5d08f00514abe26c92aeab5303e42364a7b9b260f247de4a73a95a0a64537d02120860f246da4a6394c629bc53d4a6394e60b6416b8a6294e729cc59055a7822a4652ad2c541085d539e13094e7060d568e35c82d721c551ce3c59472ab43077c9fb559f818604bcacec3b900ad566e345910aab330764acc4a718d6e29c2accc31b21c5565e0dd82d0ab2b175c9ce55939fa239dc1508fa8a883052ca20508f8f061e04078908eab2315d42bd863eaa2b0deca8a558f8bee4212ac6c5f723dd562e3368274aa2b0df4a9d94b98176114a877c031005e3942871c79329713d1e05b80569b7b3c2c816858f1e8d36ae01890ef03f535e66bc8dab1b7a367c2c495149e8f36f478590e31e8d2f7635b86b917b9098e0988262ab1336bc80d83c92079561e2d683baab031594ac04c09803e006c00890a100ad2f9e6048acf06322f9aa8ac407256509be098826e8ebb54543ae4ac9861e0c6c18e8ac89997413c80d905f1996419a5fcc52717f156162c89528ab071e0c3ba87810eda51dca9495818ace18faabfc58721e94c363c187810ef6015c261837f261954ee2b9953aaafb17941fe557b8f061e04abcc06f00da074aabbc043013555d60088013018d55ce07a82f704e155c602983bea9bf1adc1d194df095955be2f38226aadb01e40e946438c8655ae8ff8e6caad3136495f554ba13e552c01452a583b64a92ab3c1152335556e26681232ab555960c080a2aac70984a738d32aac3004400d80a2aabf006c1df555d823a0b3aa4ed49d28c1556e289814d21851b8677086e0aab3179c11255578eea1db43a8842d0ea5525619682692929555634f8678aaa70c6c96d555190be20faaa7c3a30aaa21c4921554d8276043c08b9320aa97043c09d54d585b25352467c1d9063e233c4668ff2aa9315c42bb863eaa8f2d345a583dd16a5551655582ceaa870dfc1bd8c5312e55506aa08a9106222c3aaa0c31b061e2a52a9cc1592a7154fe3558eb8aa7b058411352378a5e48daa9dc5790c7d54e63ba832d25ea54bc0cf553782960c548b355358bba1842a99c159065a0984183553183f20b32a97c5e7282d54b63ba876d06721d42a95cbe30dfe0c644698728aa53169c2e855278bba184aa2ec63928b954961348306aa472a9418f8b949fe71e1c34286de9c233fcc7088feaaa43006401280a2aa3f0c8454b551d8d1604040438dcea9c30b4ca70551b86fe0dec4b98c531291546609584db2315545e25f84bb02660efaa8ac37f06f612eaa89c1f906fe19dc2c04985930626142c0549785ae525a132c26505995446381815309dd543e26a84cb171521be056886e8ebb04bc26046e58cd61aba370c6e50eba1b82a86c3130dfe1a14394550b83b62912a84c5350a0d541e34681010935541628f852116e95106a20854ea38b13440ed85232389540e19887509c3b105c70e550180ea089a611d18d0a11307e6118c1f0d162f02a7fc0b310df048c43754fd8dfa053491bc729246e05e2a7dc68d164121be1d186bd10dd53e60ad85370a0d48b629c922ca9ef0bd411254f58f221552a79c087153147168e2854ea95f098486752a5864252ba396d2a50e5953c63c88687261d52ee09184aaa61f14a492f8321261d471e8e385529913322477f8e55051e3b02a20d12f288133d667a94ba90b3216468b54ef8f1614842a8486f90de111aa76c529063e5282a75c3dd209953a61308d32a9cf070c167405d80ba1eb63de87aca9cb141c280815f231953760f094dca9c71e542aa4e6d8f2a1532729ce6d1ca5538618d949ea9bf06d42235325a64a0162a6ec4d52405536e01f8392a99b53346d952038f2a480aa6ccb850a4a2daa8a8c03122a1535e1d6863ea11f03d40e94dffa11e38146fe84071bfd535618d94a0a9a705940ae846c826b04d416854d191921b6a2c1c5830fdd20d641a88b89ed311fc7b454cf86621d52959c03f25654dd69ba87f2a99b407c1e49040819b077c26a85550f9a033268bc5a51a2d532e08a92b0a9933ecc6c883c91f7d3d9e7b18f6707923602a59c0f52965531e0ec831f119d4b36340889ea5671ed4a444ce3806e338c9db4f39829a4acc9664d8b9e660f2479c4cf599ea35b41458d8aa96f52dc283417f85ea0aca0bec17d035605fa62bc7750eda) (ReplayFast.packedGroup 6 0x104c700547589a6305e60e84cd182d482e211920aa8c728b451a845d144551062f283f8a7ff2d2ca8c8a9a917b162c45e50cd8b4e18fa732d0cd1cca12342398ea497fb2b2c2898bfca757121c2429020a74b4604218530d880a38aa943c07b09fa059a924c4831c353abe0b68dd89caf395c7578e5e9caf11fc24b8e56a45700f401f8e54a2f7162c01e849723be1a6245ec8bd0d2d454603984250145190e3ca8642a2231e549ff8552a1df12441c9406b80d64eaa244c477091241ea876c48f090e11d47515083a4562d5283ecb4f153e0c4459f4dbb892211e46dd50758b32549a028c05122f53fae84f91be9ecb43b40fd4f0584b2163c01f92869cfb11cc7834e759cea39f423f8e789dbf096492494889d633bf42038ef29adb35b424b84811fb135b67de84831f69359e02881f100d645ea6b1ceb11ac6359c23f8d6c9d633ac424b84811b753ac66d284831b393abe2408f069ad7198434b4ac18cbe1a5a512cee51ca2120c7764645809a4e920f2d28309bd035e31a91112971018603080d72b7a462a06bc06101ae1db43bd95c681af03243228ac100c2023c04a8243049a035406b95150eea1db40f287550e9e0aac0a041e5aa5e100c29a842908460794ac889d5a13e050a0f2c63508a635ac1e285c728ea0ec4ae594631cb63ac40f289d5144a35e650d84c712e128966bc85890b0e3b9a50dca25099a286a6dec473091636ea6bccd79187e45447734c3f916e00cca5e49d592d63abc1558dbd187e3b7c7c390271eca3fac171845d13a93b7e23989e91e093abe757902d206a11d48134eaf9d5e11cc245907c9d5f420c23f90749cb707e4ad54d6b8b4e17442b6930d0f030f0402a814283cb18d4986945d28c62b3a030c64515821dd43b68243049a0184351952d0ea21d3c197853503ca07a43c18781011e035404a95151ad6043c09b95be9ad704ec15981f9213d1fe632f86908fb319dcad447c580ca1f12030c24d048601840f2d147288101860f281e9049a090c3228ac1080603243c18781011e035404a951500c2043c09b81d30fb2171c1ea8f472a9615ecac895cb08a60f9c0b347d989be54a4ac195390ada0ee4014406184f604ecadd81250256427c1e283d507ae07e42bf95911d62463421d8d6b00c21f643fc803f1aef00ec6b147d99cb635dc6b98d5d01c2161c3ec47f99b461fbc3fb87ab109a52246cc83a71af901863fc90ef00c21eec3de87ab0fe2368c76f83a71d5d368e2c482009ad725ac72d95472a9a368c6b584931b8155360188060aa8f1eec3e087ab109e522480783a71e6554e63bd84df098654e4aa3853509fa10baaa3d19902ce15dcada5539883e42bc22995809d630ab43a582b28ff3161c01988b72afe213c027804d0ff20804758515d809e013479b508f85ae239262bd15d16912b0656081e584860ce4322952d03ca54e408a95a7039604a48474ac1849a090c12486450eea1db43bd8ac10d461bd43a8874f061a0cbc28581e918ae4514a20553b8f2a457aa20d53b2b22553262bc4c50102510426291a8958309341218c572a765644560954c985321c49384bf989b244a2560c243049a315c0f49549049219143ba876d2b6e070c092812b0252555c3aa874f061a0aac8c681410a0a131489c8ac118522a5c2918bf89853551c8284ac1a3522b04291852715bf144c6144ac183c22b04ad18adf15d5555eadb812b024a070caa48775231a14fc28485e5292555360f480d92b7a55328aeca9906222cea62bc24d048619143ba876d18ae1d3c353869f228e54548ff945c98af090c32281e90176093412487750eda186c2859147010214fc62b80a3004255ec03780730256114c28483a108b6463434f8751061a493caab84c5028203f45aa8795152e05f48ae87e0aaaf2a5c0ed955716ad315e2858c57022e04ec0a08129098a423c18691a928832a5c0ed9441167156ee09d81410256137a62bc635065e56ec62b956f004a572aaddc7750eda0cbc460853f0ea955561978308a11f1dd43b68751055a1a7c8475539aa720aa496f551986222cf2a31c7830f0249469808468a457570c55251ff802e008c05151fda2be538a600cea308fe3a2a5e6c58f24552b3e3ba877b2aa927b63cb836693d3163c95949cb829a052c5e649b19cda1f7e8ff86468c8b26c41268243049217742f887830eea1db430d877b2a2a56ec30681e92b82169c31f80bb24a2572c8a28081084a10b4047809508a60e844e585cf0d4654641e086f50ea6049c262830d0276518c07e81470fbe1e5432288b90fc62a5c0ed81748fbf2f545678c0103b6048c35e84ad0fbe47f24e5c5dd0b4e18fcac283d528ea0ec48b7954b244e27cc48f89e5139627a44f685230359572e197953d2b6a07e4a2e55b5865e09a4a9e55578f22154444a88852b6a2d423efc8850fbd26c64d883392aae567e29d9566aaaf09344d883390bba184c3538bd9822a0ada517c1e10f32155488192149363093412182490bba17c43bd95152b7607a4ae095570b9e169c31f80bb228e1094216808f012a114c1ea9475076245bcaa5922703f234cc4b589b1098e134c51749b18c362f644d88f3497b3078445d91d3154926c60f087750eda0c343a9867b17b20b5cacf89b0a3fb1e0c3c0808101aa47f40ba55578ef61774121824d2b7607a42f887830eda)) (q (ReplayFast.packedGroup 6 0x59142c48c79244657942fe926b06261bf40d5435d9a260d441aa833f164e251c1ab8af5040a336c1f28cad19760d1c17182ed046208bc1098cff055633ac690858d041a1ee42d28d07269213142578b310956221c44287e706ba228a4a6ccad006e4f6c1aa833f128e09ec4a68cba867f0cfc102c27b07ca32b465d81f106a60d541ab835126f6041c689803706ee2c9464082a527960aa46758cff0cb615dc69082250b1a07ec66387ef0fea22bc681954d040a2be2aa6c31305ae1a42681c35506a22c9c188811515252c961aa835326f6344c1bb8cad020e00dc9ed827b164a32ea623c35506a64dec6898377195a32ec083803727b62c96070894daa9a311a1f2ccad197607c41a9835506ae2c941f28c81021200ec9ed8af7129a080c681827b03f61fbc3d480df01c2336c9bd8d129a070f946408cad06a62c3c1458d0287cb32b41a9835507ca4b04587964719b50f9665683e5006e4f6c65d8b2506ae0d4c57b820306a22ce44a681f10ee20d543bf827b03f61fbc3d48ceb05760b5c66d8b4526f60aa437a8d13167e136c22f8b4087cb0f94592c35306aa2c92b23c27f19d54ed62c493b528e959161a9918126da342c2078c5eac872cac5a582d716e553fe31594feac431a8cb1056418bae1802617cadb0a5230ba959c1f300ca1ea2028c1f100a1405645490d895831bc40f248c38b1a230c56048198b22195c308472d8f161cb22acc59926f1155e2c783cd2565085e03290150ab2155c40c8216a02b07fc2c187ef0aba21e410b45838b0607fa40fc2d504aa1ae437f87870d0e207c46386dc903f207c4159014a5b714a40ed92bca207571c88189eca557146495552398a324b6c91c91c2911702ac3f448839116220a31dc3570c761e12909c1db242558fe26c917eac7b14d492b562382c6588ab1dd0af00223392b1cc1e3034158de2b49346ac6b165c30748cf85ae233ab18c165247e11acb18563382ca58c638a8306ac5f07ac1b6562d90820d92b15c5930d61459636184d722c958a62b6857f0d510e5e2cd8396ac4f18e41db8456ac030df42cb9600ac4b0f4c1cb562382be00a2b10c79b0de9587e1f685350c0e10baa2dc1c30396516c284561d875e18e422b561b88a2114c3bd81cb098558660e28508ac2f1c24284561588a2114c3ba92a8a47f059491f56138ca654a2b08c70d0e221602b07c631100158362c6847b0e460a7c560523187ae48c2b05d2092b9d02ee05d8456ac13011485756078b560eeab02c5ab08ad580e25784f328fa15dc23356018bc2160264dc6c71935112e2259570abff01cc020809eabfb01cc04f55fb83324ac2afcc661051a096aafbc01d231957d603680731001509e2ca9426abe710ac0505427808a509aaf8c59510a157be0228599083a2142af6c0410332482aaf5c58f275d57a643c80690432053c3d455e78cca0972af2c5d507c5578e20e9108abc31fec96855df8c42148c99a529589b656d2256d4e3252a12b2aeec7210b0a17eaaedc69b0d425172aecc3550d8a1e1264cc07d193116f619c87568b6316f42d88580abaf005c011809ea6874d0c151828d1cd5575636584c0a59f0bf496753439ca20a3c75e4c1fa4da09ca5dfcc1f29f62efc3438c1c947b16349a14a27884e4e1a4d7ca27145228f434589ae944f53ec5138687134d53ee34294fa8cdf19cc3378784aba711ec7724f0388fe3c0a359c7870dfe496c3598728aba319a43338784a0b307743c9905906cd4aee385830a8a2f1bf428b8726a3f71e2c290868d0dfe4aec2a640b3816647eaae7c5910ba11b0636086bf0b0157362f194509fa71e8c4104fb79fa63f6c23f8fb6ab971b1491952efa5de0942ae1c5b72b85571e3ca9314ab87170c89155c18f361d3aadfc3ad25e156de3c79315112a225c46488b50db61d9432555b58d861302ad5c32d25e956a602195858b2a42baac1c5e1080156062d78784aaff51dc2e84be997562fa28bbd17703413f0621a843114f7166485748b394f63f02267c4cf116555ee089810d06ae475c0e9815724691b8637094de9f473e8c13f8f0caaaf014c1de53338c46537a770c1dd06c92fde3118ee126652fa65fb830f17d120363118649101a08d2a6fc78f0c9522ce310878f0c9622cc45c888529bd438e0ee90e2aaab15d42b685d081f715f407d54df90be537a07dc57f01f600a25d0c59717421842809d01308a1529e3358466a68f15c42e85267969e2c641878b3ea4331adc26794a6a41315942b786109dc33b84325486f8c4221ba8fec1f9024a04a490451018776404e1e08053100133be5878cef16450e660228398907717a41fc482d8bbe1842410c33328950b1e41d8837104220ac80982c68b7f16cc2df9122901f1e3c8fe42f38f26078488084d524cd06ae4079135105a20dc17981ab2431042e2da85c1224504162c78481268d000e0858003020955360f7804d0f671ecc0fd53358f2a4cd2aa3c5a727b92bc61898af0959b148c2868accaa77125c7824d3f805e34fa0d6c50d035952563859554a91b193cac252438c56490aa3fc03328fd51d62c4948c84cb1b2413252df8e1e5252916c709245904d636781348fdb0cc496f41f583ea1fb2610c0e12689305e60b9475098e3082a9cd53b29c554be1568749056554b67e78e01082a3ecaa8cc7910aa1545601b87c4a97b) (q (ReplayFast.packedGroup 6 0x26a2a1ec2ab287959ae1558344902f0aec40b87b29037034c4ca4817902e1ff45224807806a206a12fc0e705c6097c4039172a62705641814cf783de16242ea931304012eb62c78bac95931f0c8588cf6955b2ab45644f799ef20a347ed4217806e085a456c0310b1222b2b34c37906f65624b344cad84c20b341658773195950f60138019287959a6ad8895aaccf1dcc3b486f4948b169452256658ee61d42b31c1df0f32155444b86191472259c1bc837d2512020432b84332cc3444c4b1565f9392314c5195617885e585c219565d8496255ab2dd659004a0de429d809704b9596629a8900acaf0dec1be94b8ac2f14ec04d544386fa0dfcb0b4e65898a3992969c1df019d4a3e0ef92d30aa5470630b9112a2bf077c8884e718a52076c3c584c723824a3c2a84e69aa42444a51cc37b06fa5932069c24301a527de7348e7093eb0cdc56949f18c26444a47ec8fd18a62422481c7910a9a1354266890313c224224f7d15f0a9927ae3c887951471279e836901d13c7101c82840d38482034a4efc91d18a624b2480c37d06fe3332476c6212405203e29485211255034e12280d28f53135440740d393e259544f1890106fe034c3d489df240a27ac9e5946e8f53173c1e2879503be1884476836f13ea27844f586b7099a155496388951122225c442886d0c32515c944804f00ce00b402f87bb13ce117e3d4811f08be12aa4f0c37b06fe248609584d90979034eb2a89e313e22404069944313ed034e48089f12caa278c06989ef015a2482395c3190e5524860ef80d10c32225c8f3850d13cd034e1be837f245a1c2449085010a1614d44f0808701a5595631e9654a88702b40ef80d10c32225c8f3944324be142c4f792b9124159561bd837d018a1162b29d073205611fc84056518de24a4a95cc15b2571593e2958515146d59363188450a79f0dec1be80ab015a4f3a3acc0c50eb1592e0f18115034559264de8c5314394f3e5068759132944c69e7913101ea42f2b23d24d07320682b22c1e70666068a6eec5f7222105fe0bf82b69baf078c97b4baf9bae3772556c31f15592b265568ac9175d3b160a992289c2f0c4c70b4e5f9fa23bfc1488ffe9c9704ac26d813e85130a2414f8e7085133b1472f82891c953b1614382a11d8913ee3c284fb1f3157fe3a087350f093a6680d906b092e3a62af3c1db0a26471aab6ce9f09024192aadc50f0a4e147c57351ef8a52076c8f7534380f61002102d34304092fbe2ee85df0f091ed62c787b497cf0a64148900695e31da433c4ac797ce2bc4563831f17dd2bc61888af0a783159c9e04fc3880e3f0aaa6c53521795496335846ca9eb01d403b85ee87ef02fc1fb54f38d361a842c047b5807e1ed41c84c7d8f3e31f2a6bcfb508ea3ef2a1ec19b0235477e8ef869698435154156447788ee30821fbc3f710014f6e2109378a79704ac36184db097d481605684cb240a21c4ae353bd83b6144c2a9539b83be53d2102c2051dd94e1e27987d8a6d707ac85b40e1882a03847c25365a9e6294a93ac5e909ee0ffa8fac07d0bda089a7ccc66f08d93e0e27b883a98e713e40c2853e81c30384201939b1cdd038620180e1002a57c2070d1f51f063b047ca80e118e60a5c7bb4f839f323e0c20792749f33105c7cc51f59f06103c20b936526d6100c8fa859b1f3a120c7ca536b88064e047c98e831f414d967c1840f082e11dc7ca8f9924eb3a0c7c84f838ad23e0c20191f5a70e3e5a7c1c0fd098a0502741c4f308d939a6146829f054639a2738ce7105160a747c14e719d060a147384f89a016125c7f44f3989ba050273dc52311c939d60a5831902f5348628e8f389a3b18c41dc845695a71e8cb174ac38ace15dc3584aad955a2b245698ac29a2710a48f44d0b80ce05cc206808a9a0f0d4c1a8936a9a074d9414288790fde436a103c81503e2198406f889f0f52081ca1e4cff84aa3dca675c54924e9336e9368278999f0bdc13c4cc78b1a333a393c6830bea1c9a656c1c3060d21f62a8849d10fa224a3eac78d029a14743ea4c818f22556a62fc70f2a49311e3ef91e6903f0c5c40f41af835e487c4584b3182b648b429c91150346069421295fe964b088c03a956c95f3188c4a6c79522be571a4a3ce7b09023eea451cd6d1ce90f961f28e3a910f1f6462947b988060de40ba91128f67039caf3460fa3ea3bca1f2d021082a41c21aec5e107fd0d1e2dc85c50b010cfe70094d71f65097621895830871095e3ec9339055d08169a18f8905163a32101c4151df906ae835847f20bd05d62bc856b0c1d053e2b785670ba1038e0fb823e801332b41f2800901c64f6c01b81ab1902053c66d93bd0546311a0a7ccbb06aa0a2c0a78175161906ae65680e3006e4f6c00483e519760d4c1aa92c119b6053c0ba9647161905d60f8825704aa080c4a087b2829f0d541ab8af304aa2bd2071c00907ca0d4c1a88c5f020e04249b68cdb198e0b8c9b58cfe801309ec1f28cad19760d1c1aa835706a2081466d833f15ea2c9c0048c5f02124db407e8cc705c60bac1178cff0556065c6908a930b1a19840ec81fd02ea1fbc3ed88150f6e038c12e400984f632b401b81fb27b60d441aa833f164e0d5c57a820519b609ec1f28cad06a61fbc3f987fb216222a44a68009029e038c06f80e719020d74663918123b608946858d1d0ba6) (ReplayFast.packedGroup 6 0x1f4c452862b132a034c18991a88fa722642a647c593fa5954b2b8a39132a241c51195c70c4646aa359c37b06fe314c2b1c9732d1e06b44bc43618a164ae4b27417b89e2263206ec2d706c101762be856b09e21aa4170968f13fa009c012857906fa0dfc0a5805d1452148c3c881db0aa22244449889d225a210406e86f70e0628dc28481c302f6034c4ab822b0ac609e4359892702f11ace1bc837f05d20b9c7a58f5508fe3d422b1c05d09e205ec069899b12ae5a3c0ed89fd0f2228a429185511122227442080dd0dee0df41bf8703146e14240e281b9226a158c18682e906da42449358a188ac705ec4ab805d09e25a3c514852303b627f43c88551112644b40a5817901fa4daa0bdd68f09e201740ed89fd0f2228a429185511122227442080dd0dee0df41bf8703146e1424449912d239e03f48cf40dd83b61e44a6b834b114203744cd80d306220d9206ec62b0c46286451c8a3a80bb05a440783190dfe13c44fe805d135e4b6a02ec27b03b6037402e8a0d12320c64b47878711f61acc4ca80d302f6188431286272c5a017447783192d1e1e1c37f88fb08060dbc46e8729221a1cac33e8563115217f20bdc3190f0e1bfc0a5834b0ece54ac3f2884110621a0c0bd91cd298e201c98f46b386321bfc0a5834b06f20df4315876711be1f9445f817b2d1a1caa06ec05d12320c64b4787870dfe052c1a5836f2caa595c51c8995120e288c0eb80ab0c461acc3b3952b0fca204c418868302f647348ad8235263e019401a80dd0426081c3e946b393fa430a02ec57d0ad613c435488fb2d1e01741bc83190d0a0dfc800816905c21acc1ac83408d6705a42b580250af20de400c837d12ae092c30882490937026c219405d8afa15ac27886a9029623ec37f968f0f0e0c6434286b30e52234c415931f11b61f8c46c887f13fa05a4013801901fa046c91b849d093605f413d81d701ce00e403281f308060dbc1bd87c51af63bc41e4804f00b914c64c785310a5a28a24c7ca0b0a5e281247dc96302d239a4278c98f11f613c4480850b13fa09244ab83112351263e278837f213a245a47dc4f106fe427447d89168f5b1eb402f48fb89e25964480850b2d1e27f44c788fb0f22076c8d68893225a54dc4d090b32d2923eeb4788fb0f2659744f548fb91f6255c18884f12886051c53a88f691f7263c01284f12cb200641bf909d013a510c0a3968f0afa009c2b590b30d5e046c4cb88fb062a47224cbd0b32a3a250a4c7c4f11202142ca2181c3028e5964b478a05120e1e4453a80870622441c4ab892781fa522a48cd68f06f60dfc4f7490b9c3250fc71944f189e225e247ec9fd2cc6242a278c8fd123259744c789fd1e622244444899709e228e44934997931e5a3c4fe837b06fe28140d68a0718a6283c4db498f8a1a143c5024927ad1e27f450681ad279d246647e896f0c160de41be89190a7610ba48cc50d2d1e06b43c88a390e060d2c4fe837b06fe263c4ef8927125a314c48e8a0f01a6246431588a1112215324c7c9fd131e3a24069498f8a1a076c4fe968f28c2224c8969537035a28e4b4a89972166263a4cbd68f0f220d2c4fe8997137218aca4e90b31339265e4fe879106961ae4a4e862b2166268a47ec98111fa25e2481c45d297523f64f5968f13fa265c47e9657120618843118a0d132606b428680d3279f26e4507c2d72809240e481896e93df1adc35c9648920727ac28689fd13dd23f6381834b2d1e241c0d6850d11fa1ae450788a11122240a507c6210c462414b2a88f8932f054c381834b2d1e27f40ef95c71122265c35b9447141d265e4fe95c711225a3c1bd837f132e287462989bd0d72283e45086210c4659dc506499793fa571c448850d279e5a5c35c88a10c42188c5079655132d5a5eb4c928aa79f27f4ae3889d1122077c1bd837f2d2e5a6445086b5098604743f380ab015a4f3ab4cc6210c464f3e4dc9655279d5a5e4fe95c71122077c35c88a10c42188cb4b80d305ae440ab4bc37b06fa0dfcb0d8992ad2b3a244ab56938c4218ac4cc569186fa0dfc2848c930a015a362f8968cad1f15f42b585790ae626120bbc60b06f20df40bb968d810210cab43c1152d0d5a2e1bc837f2032125c83256899d3e11fc742568786fe3a5aa1fc47f1c754866a1f95ac88870cac8c741b5912221b444a888524320e8c0da8442a8c31e44a3053098f225184449912d03b6144c0a69309052605da5fbc78f17ed535e1bd837f0d6e535ab42c32926255a0e18e82d906c126761bd837f0d6e1ae44ce5681a5ea1da4a25567f863a250a8dac1df2369546e2be856b0af215cc4c2951b130159f631187a8aa9f18acaa7567b8ed648cab3cc2d705e539a6201856b0af20de41be86171cd1473618c91cc93730dec1bf89b918a6283a47ec37b06fe23f2a8dc93d069e188c45286b70d72546ab2fc24b0c21535e35c965ea79f0dec1bf899118a6265a4efc37b06fe1adc35c89de9fb3188445d47d5863e1f52635d4d7091611cc7ec425f8cca097a4ffc0a7279d27f64ff84cb098e27f2518c32b15a51ee61be87b893ff13146358a1d09a6134451885cf13fd3fd62048ff4ab63188c94549fd93fa1314ad85677acaa2652b3ac08728b159ce3118a14ace31b1437a4a2b93ae48fc515566f8dfa1e343944c6b86f60dfc635566d83921e124cec99d18a6))))) (q (q (q (ReplayFast.packedGroup 6 0x22744208891226a225446481f501ca01742be802706fa0dfc13d968301a6255c1b08275071226444d9923f13864cbc48e92a32d090e2635c82d51fe50d8613d802700320df41bf812906c24b2428083890a12046c8cf436193fa5a3c066898d0a420e1c44e88412d06255c0698893117e22640fa879106c20f7e37e897886c307ac394830d06da1e94a8d41f5ad1e1e4407280cd00ba27f41bc837b06fa0dfc342868b0d1219fc4d789dd29ae48fc51b850d070e225444c88850a620f7c0fa89c9069a0d8423f84e9201a10f4452436186fe0df402e89dd247e03342be856b0d524184b4596870a8107d61bf837d13ba48fc51b89fd06de0dec62982611466117481d84ab1f2a0e9408f81f4836b12ac0d891f881cb03342be856b0d520174b4789fd06f20df41bf80e5036a40848328479090241bcb4483610f0e11044e8923f070e284c2a08893033222fc21985f10a2d110607289fd06f20dec1be837f1472114c228961b038a186c3ba85090a82518c0cc84330be2190a1b0c37b06fa0dfc4ee8a19247e586c51b845d146506d6066805d2d1e0dec1be837f0d0a1a2429889dd143248fcb2a96571472114451b899b121e28ec30d850d28b2077c621911081cb03342be856b0d52037402e968f06fa0dfc4e68a0b247e1a14290853d20dd033602e968f06fa0dfc48c89d3145248fc3c38a210dfa153406687c5141903361be8379019a404406689fd2d1e28a41bf837d00ba274c91f8a210a220e1c448888924521bf427580e50f0e24642a688a10c4e189447780dd06de0d84341867d113e1fac422887b071606d423043618afa15ac3548360819b27f4b478a2906fe0df402e89d3247e288428883870f0e224437e89190a9a228431589950c4e18942be856b0d520dec21e84410ac6410cb47878701ba23bc1b786830cfa227c422838b07264fac01980cd0486241a2b1c37906f640322a6c349069e206a1c4c0dd00ba0df41bf8537247e27321c3c7910a99037606e896f00ba15ac1bc837d06fe40448268531070e0e24240847920aa3a548288aab287a3e4477984631fe114c61bc837d06fe404423f904c86c30df482a40dd81ba01741bf837d247e253a06ec0dd14720d844b343dd8d720b5c36f436187ba25e2115c1590afa009c19887ed2c9609d206ec96f00ba0df41bf80dd13b648fc51a822b28c60de41bd837d06fe586c50a83dd06c24042115c0dd06fe0df402e89db247e28d41bd822b145a586ca758a1486c30e0c4f08a0284570dfc1bc90192d1e25bc06e805d13b60dfc1be923f146a145411585310d6e05642be856b06c21abc3548d3329d22aac4e292e30246255c8f982d71cf114c635b837f06fa48fc51a89fd0d0a1a2c51d89ad0e160cc4a9989c5120622044488f31218a255c0ea918e86c30dfc832422b81ba0dfc1be805d13b648fc51a8933029a25bc28a84032d1e27f4012837900321e448d6853f112221b41b0899924e62854b2b809d121a08ac0438e1f0902441a1b0c37f06fa48fc51a96552632285206ec0dd080605d62b5857906f20df44f840dd8806009400c809f01ba017420180250af254844a7929b24f103764b784032d1e15f42b586a902ea037434285f720e103762be856b0d5203744b7840300ba009400c837b06fa0dfc4ee923f0a8628dc3dc819906c22864a5c809e86c30df41bf83dd20aa3a54241904c81bb25bc201968f0afa15ac2b186a902ea0d8406e898c86c3100c298852b06c224d22b1c4030ad615e430984f10e1624044b784032d1e15f42b5837906fa2384359875724ee458c35789570a3e201c3e98562900f27f4a0282d72ac6270a3e9c4f10e16100c1bc837d11c21acc8b1895712de145422e968f13fa550c50789488d670cc4a90456386f20df41bf9057204a101c83c44f180ba253a115c37906fa0dfc82b9025081238f20bdc7730ea50376342958e80bb25bc06e817b0afa15ac27886a905c25a3c01380250af20dbc1bc837b06fa0dfc342852b00ba09e43e980d304561accb47817b01ba1f4c4ab840309e214f42a296910ed2208406e840309e215140bd968f0d0a15f42b586a90ac51f967248e31202e103c71146b3a0b641ec81990491f4a3dc47a4866501ce0e1c1c485a50bb6359a2b1c4030ad615e41bc837d2382009c1bc837f033a4d7c8008317128501762b186b325720172359c56301ba100c27880270a8a5a4409495a72591158e06e817b0a565a3c34284030afa15ac27886a90af20de41be856320b640cc20386172109158e06e840309e214f206ec0dd00bb017448b40dd81ba258c4b792b92d1e05ec2be856b09e21aa41708027004a15e41bc837d06fe1a1429087d323461acc069827904563e947b882e32016065c21840dd86fa0dfc27880dd0a7a323c3b4968f02f628143e98957004e158c09488212591158e1be837f09e2037429e8c8f0ed25a3c0bd8a050fa6255c4db881f1042268206ec50b2d1e05ec3c386ff069627f429b86b301ba142c29b85632d1e05ec1bd837f0fca1ad494147e58fca1a143c386ff069627f49fc47e58fa6034c1bd837d06fe1f94b0d96932ce6264a3f2d65d0fa71bfc0f08e168ac71acc2b1968f02f61e1c37f834b13fa037648c89bd0f8a28343e9883f114a18ac4ca80d306260372359d68f02f61e1c37f834b13fa1acc48c87c5141a) (ReplayFast.packedGroup 6 0x8c2bd81f705c63c743e9889b1f22111420088750fa21ff48788537251208fc040908c8ffb567c27547d3900a1ff468b91268f8b13140a140e39272038c3dcc24512f9038e3cc85d903f2038c927921524a6273c1be8a110a26144449287ed142d038e18680e312950b0e17682c1058645e23c3d2bb06751c067608ecd05023952371c52113c91b6e36d892f0a1a24a236dc5130a46287a359c31312951a2618680e312a61a0e4898311129519f60ee89ec81c707e40fb8303060a07143ba80e28c87005c2b690ae8c4f07747ec462586263b822ecc0c50c7a038a2d8c883238515f60f088ba8a9b07e42a64579908248ba2b9c57f0ada1ac22b5c51d2cdd158e2bf856d286d1546293924e8a9b0454156437d82ca0df2298c1f903ee0cbc8de45178c6e08fa278c7730ed60c9c948830689db00647f544eb8c7a55f212dc33722c50836106855f04b513a61e48033057629149ea87fe89570c1c181849b8bd6505a24cc6e90dde1e12220c07324750e46ac4844107220f1c6d3446180321c3c38985b080a3169402844419b360e461e583cd20190e26245847520490dfe243848508e240a20b7ce0d1ff605bc73f437d83f207dc38a830a86f3142428187090a8905d63cb883c81a7162c1c840278f324862012c6bd12050066012801901a6009c4fe837d06fe26044b7898d279614840f089731cda46a44488897061a59fc189831f111218644a78917247e05640f1811512f2592c0cf845d0a7a020404b91f9222e23da012c01901a627f412688f712de26340ee852129de46a444b830d2cfe0c4c18f8619129e245c0ac81e3022a067c51c80812512259a00cc0190882009c069838913fa0dfc012890d279628e40f0879912122414aa7824511f10096126802706fe4f2cb2b844101a60e244fe8a15048628b40f087992a9e266200cc44113020064064860b06f10066069844113fa0064b318a088033032401385cb0032009404f81748883110406989fd262e225c45a8461093217c4323449981920de6012837900320df4b0b4461819219042b580250af20de400c837d013e184cb30444181a61e5c1c4802713fa0dfc47b93cb048607844b9893d2a9e595c4b340d392ae092406988f687bf148ca9b40d3acba034c4fe893d15f226021c4c38912b50e2e3a386168713173c013437ba5d243e21b7c8250fe10d863ba875282ef1e8c3d0825082430c3490a40e58d8a0b4206ec78b0aa10176194944a804f5a3c3c884f102ee0e2401396572cb659644fe812100ba2884495838b0a26535444a89a71192525ca2689bc80bb009c0bb84f1024207841b0838913c25a3c3c896572cb6596402e89fd07be3cc444a8893119244b4a4b80dd01ca24b44e09553025226a4115c2610595037601383892cb205dcb2b965b07be13c409081e12d1e1adc06e910a824307a4221895681bb5a3c01383892cb205dcb2b965b07be1e4427889fd0d16048444a80dd119226ac8598957292e51344e1412193fa3cc48d689572166246a06ec45d2d1e1a2435b8027071259640bb83612cae596c1ef80c9078a03744fe837f112a221443f84ab023a04848df80fd093243d46d64177804e0e24b2c836100ba5a3c1bc837f02ee14ec4b7822b13b223fc1b787910a1a077c4f09025218a275c44a86b706f61a2c24b899f022a3a8a21ec68b05b24162115c027071205dc29d802702b20cc4385857d0ad608acb2586af2cf61d4a0bbc027071259640bb83df1442144c49543df8a1a148c4984177804e0e24b2c968f02ee0e2c4fe8791218a46b40ef88f087175a3c4fe8a2128c224aa0bbc02707125964b4789fd02ee0dbc1c583df0a9a2884483892b13fe32044de83a512ae5354a2689a687bf0e2c24f817706de009c1c496592d1e15f42b9845d07be1a2c4d590b312ae51343688806874b07ac221438b86c227844b9436f804e0e24b2c836100ba274c4ec845d13c2275a0bbc05d129e5a3c1b0836f0f22224c8968891111222541c4802700ba27f41bc837f13c2242450e80e5125a077c0a692ab0ec20dec33d868b135242cc4ab944d13820b5c6b6910302ee28b21bdc8c907165a3a1b7c9fd112a2214b4786b70956048c013870b112e22d41c4965906f60df41b78a2113860e9433d868b135642cc19794e92ac6255c0e2876b11fa114c3a88a35142617c41f0c6212b910e96b478791112a23241c5c9fd0db50dbe1ef836f112a27f4442968f0d6e12ac1c5868902420d841e280dd06fe4ebc6d6438b8cf627f443f968b09310dbe448888913fa2254442968f0d6e12ac0d884ef0e0213b42ec84a711920d841e2837906fe24ac80c88ef2d1e1e4435b80270e2e03744fe836f0b160e2c422884b2162227c45783a50d2e1b8c1f0806726110f7e4fe88952d1e1adc3c894d086c30d84126946e86c303744fe837b06fe0d84b3484df18a6258c013805d0a7608ac4a7436186c20e2606e896286c351bc013802506f200641be860b093503961be837f145503363c886da804f009c07280cd06f60dfc629805d2d1e1ad435b899d13ae07d613082cc819b5a3c3c889fd019a26342908387112a23240fa86da81cb01744a789fd2d1e03344c68521070e225446488990f2203941be837f247e25241a686b91fe60b5c069895706c20f7c452436184965a4a013c9fd2d1e03344c68521070e)) (q (ReplayFast.packedGroup 6 0x25124c0c0e312fa2be4479497991ba04f24b9c5910c21170e02a8e928b6f170c2db858092df059438a932308d60c1a4b3c91d0341258e0f1919f033d256e76e828f1d75255e0618028929f023404988dc9293077c8f54943807e4e9c12c493d8aea16ac455c057005121ee43d88aa92731c243a8493580de5592499d323292648fa498c6fd0a22228444880dc925f0a440fe48d58b0223542e8492d898e28ba495c5251bb916b62d695808b6316c40124019803253ca1a3c019068d24a600c9610924f006464d49258032588a48ec01924fd042e00c810a92370064ae146c180321b0248cc0192af5245e00c9244921f0064aed45bf803216fa486c01913a9242600c8e5a920f00648f6490580323022131c01904c5240e00c954a92030064a2e48ff8032519a47ec019264123ee00c923491f3006487f48f7803238ba478c019237123be00c914e91d7006489148df8032428246ec019213d04be00c812e8053006401445818032160246dc4d512b123660fc91b71369234e3618e4b09b60aac37a48a5866a2622441c3e11289220634685210e5121d60e3966c86cf07741b346258f1a18921efc1db07bd0e26243838890970d645564289861a0a2241ec1e12205030606080569073164caa3426f8afe09ba418c7992b5920960618d1c904303d4667481b8e125422409c037198d203e093918a901b1654b124559883a15623ffc599144d1fa603892ce87ef18d41fb4689803208b407191d68d07076c8e3451d8a3a53f206bc0d70175199616c959884df1b2413745f98f164c3a2a6c78d2a1912263358d2e888b123c24442c18f26525a118c5870bf108be11782310582257c12589530ffe493a160c22f058223cc341868902a6077c11881f903ee3d7c7bf86651e4d0b06126822f8d0608c411780e3069e15fc2b6857b0aea11142a683e10fd2254c4be89450c461e5c90a883710562034995815b12ea1c0c96288a1127e1ae4160480d92fa08c42a68953242a20fc44c81e112be455c3ffc51f12d51fa6285854d046215ae92789528a9b09242224231846208bc2b5854d012e14ec68d932a8a9b15ec2b6854d0c82184c0fc81f70ad646f44a5823101921fa41718f1d1f363b042c486451b0d1fa60fb8eb70af615b42a686410c263db42c48f17046203243228d8085830b044c2454d92fa0934118430f849a25f2118c6830a9a0c3c118893e8d1315ac3ce822f0c1644544ba454d8a9a254a341c1f903ee15ac8de894a8a9b092c222c22f0ad64b8c40342c18ad607e435182ae84631534117c22f03f207dc2b591bd088a1a0c8598952845f244c0ed81f903ee15ac8de894b02961ffc071834f05823ab475d8231045e20344be87950586251434487e8901b07e40fb856b237a252c75d82ed01c63ab41178231101e251440687d381c60d3c0fc8799242a20fc41b81b70fa62282407c0e3045e08c41a788128583244c0ed81f903ee15ac8de894b02961ffc1608f2703f207dc2b591bd1296038c1a78231045e206c4a2824912a61e6490a82c3107e203c0db481b81c608bc12487e983f2038c1a78953242a20fc0db811d05950b0648981db03f207dc2b591bd1296052c3ff80e30426008c00b88f301360b0432087e90cca37bc043895f0c164ed47c0466581c608c447980ab069e0bb4332894510270b0c3cc880d8496254a332c0e3069e07e486789710496254c3cc92150ffa20dc33289828fd3190400b8023013623cc489856b1bc2021c4af860b276a3caa160c0e311e602ac0ed81f903ee15ac8de894b0296084c38b822d12fa09443ca868914ea251416087e9101a3c6c2c4825524451fa634489450ad61e7c3ca80e30c4602ac0fc81f7237a252c1a782c30fd2203e15f8f728fd31e543db81b7112222c441791e70c920bc428585f10dee1d52160c0e301560d3c0fc8de11bde0b043f447ff8ffe15ac0718249049623cc489897d22b6188c3ca8811226a226445891e7277a192428589750be21c248b147ff83f207dc2b591bd0ffe254a403c0e3045a0942402c6230f2a4a048ad47ff8d063d7a3dcc5290a2224ba359c837226a20fc1a780ab03ba234416281b68ad71ee40fc895313121e343598805122607649178839117e1ffc49f82ad055e03f433d856b12ea0df44a586ff029648dc4b547ff8f72254c4c486b3100a244c9178839117e07e475c87ff0cf647542b5894512ea201c1be894a900b20144a587b913121acc4a981f90a9a24fc3ff880723aa2512403c2d319fd20160fc81f726251ace4a981f903ee1acc18f830302b2244a3ffc57f03f215b413d953e8ffb07e48ea46b38d66254a3e9c6b52ab9199635b88a088c700e49b340018cca000423147d1927e260c40f894a8f7307e43dc82af15a658a23dcc93f0afe07e42b68eb915a61aaa344c1f9059a0b2c3b5866383760db22ecc1eb231d111649f894b062a244a1f0c1f9236d0b9e095929485cb1e54310916d2511038e49c80e3048623ca071c0e3127209044a940e392721ee407185d90f324854929896481c724e417280ad01c50b962ec896481c724e407187b90c420c3c3cc834903be07e40fb88eb088a3c5c7a78eb705ca0b9c34481b70fd245e495b88b9006e168c3318cf707c11a260fc811d05820b2c4a2444581c60c3c49c87b9127e0c4c4c483590d12188418685d903f2) (q (ReplayFast.packedGroup 6 0x105c28585930de21abc2bb8439282a10ba1bdc1cf0382050a1b1c1b7215a34d423e8363191a073c0e091e502850d8e23c8d10836f091c28587770ede15242a3854b0e9e06dcac1942f004211a41bd83631a9211e4691436388f60d8a1bdc54716fe0b1c2898a9e848f0b1c12387d115d9091e28685470a46148457741b7836e091c69a90c11a821254381424788f635020dbc5f1058e105c28587770ede151c2a587d115da1d4c305830d1a6206dc5718ae715d2139427386210afa2ff41958ac50696152c57186210f2a152457281cf0efa192493d88b10d7a20ac55f92ad05e106de3bb876f0a160b1c3e88aed0ea60c3420b860b0be215242a3854b0a26076c61b8c3518721e5431088bb17fa0cac5f5834b0296091c21f92c3113206dc2528554848f151c2a58c3506f622e442f945724862a141238b9e86f7151c2a5837b18691f4616385470a52351a3dcc2c70a8e2f242898ab68e071c0c64e847b0922324464183d7232d1c0e2438c9486f71e548fb436389223452163c2c706c6151c290850d0e062c743dc837b17220cdc5a947b98a92151c5c3470386721ee21bdc2c7098e14341b1830d293e151c3be82d324662cca163c54716fe14445c28363061a0cdc5a7854916fa0ce458c879906622cfc38181e1058e2cbc0e7877d059e094c1bd43638a8e0d8c3dc8b850a222dfa3dcc5210a1a2e42271ca850a422a321b1c50b038207240d190c1082e0694040932b0eee1dbc3aa85f1084a182c21585470a9634c46888d3509c611e461a8c3922e22a12163c6bd05a6095416383628f5f1d9c570851115b9105e20b854716de14345b547678a2614a4619475f96de14445ba475b8eb6148c56f475b95ba143456d46638aee15a43094417882e34c42028d110cc6105c698840d2712319220bcd4f082d1b8e00893de8d67197c3308d1527323372331c4171a7a102c69844178a8e152c89c939f0cc6347c20b8c608cc710442098c6c8bb7134c8d6456b8d1a14bc39445318ef61db431c863506ca1bd228ec6bd297513c627894e7059e1da4331437d8c0e183436043658d4a1a742c0435f832242ea0b5c5db1592342a0a8c58f007e11fc8ef40b38846528a007c00f11e5005e3f78da2801f02cc49f822f02a20ce448980b3001e08bc0a883350a620ce400b816b01c602ac186857f0ada15ec2ba894b02960d94408882f107e3b841af875b0ebe1e4c1788235130a0aec3fe894486cb08bc19a80e3045a094444c87990b9617344c188db262905ae0ee81d7123d05460078988802f08bc49f88a512a5003e47980b3045e05441be824b02d6003c07195b112f9003e011801701361c5c007856d0af6142c3dc83e72cbe10d20a8c8070a3a05442e6852113f50546117830d0dc607743c6836502a220fa28ec22f061a15aa0b5c95f02d6092c059822f01c625f4942891306fb0ccc49f416b92a608bc186816a82a3226498a84d112d502ce05981f902a2092c2e5837d11b20b648db89c686fb0ae416a851c82d7149492741518166092c479815102d60df40ef86b30ece3d14059822f061a15fc0fc856d0af615d42e585cd059a254c4c2894511b6568a3b3cfcf1f9a3f4438f89888d6708bc0cd81f919110df632b80b282a323cc489827b045e02cc125834502d60cec385879d0af6008c007837d03ee07e495d81c502a21d3c2858147061a075c4a9835f107e25ac3f1810128890546318860b02a11ac66e98e07051a37b2315c709298515ce3c485f7266d14ce3e19366816702cc299857f0ada15ec2ba89848a67038c11685cf04a225644c084cb098a44ac4b8451d938e0b4c4f9439b8d861bd2059c0b305aa220a059c0b30d1625aa059c16b11e6038c11681f91efa3b54145825104f607e41cd91b7045e0c344be894512261e3c12a81d7129602cc28e832b13110e6e36981f9236e08bc19b83290fa105ae13d857f0ada1abc2e5827b0ada15fc357857b045e50ac071822d0ada005c2e7839b02d642bc128822f0e96008c00b8337013610e2260c7950c950e6e2e7827b0afe15b400b839b0d6215ec117942b0e96575c251c8e312bd0b16055894882d709ec2b9415187fe2002007c0e3001e05443ca86232249054600788f312ca4834a2b81512892139427381df01c602ac57c83a10f2a038c311834f03f2131432590b5117222c435a84a3274644d408e8235058a0b3c26089be82a323cc007815101c61e54311816b243907b6293967482d7038c4b281df01561f3c06780d10f2a22642a995c7069e4834a2b8067081a0f2c0f684a5098e06dc0b58533111a42c4af29397100907b60558623266222c489a915b046a4e5c3d783a882a323cc0ef800f0f2a038c0a892630156188c32488b90f9e034401688b1226a217c117830d2606480c49580e310d225920a8c96502a21e5492f9201112d0546071862303be24ac055879512ca48742f981df11321f3c42f931b01a2033c016920d00ce2182059c94b06fa25d2007c00f049625f2007c8f312a62594071822f061a1e6490b9215107e1f3c421802d106e44d442f924f145e18ac938924324d602cc2068067001e1394434400f8796013c1ba822f061a4854420879903be038c055834f03da1d9c25183a910b621540078865272e054428687d30d6626ea434d271248649ac1e5939721a221a23e8c9890fa2) (ReplayFast.packedGroup 6 0x294452682d714bd270e0308548938324a428049bf852e0a6c78649bd852e0a6c77f49bb8e4a1c8c83849b9825e12f24dbc6c32a2d26d69db92b30f8526ce1518e7e935f1e1413a48758bd2100227fc4ff10e9097e82f8f971ed63fe412f904e935b3d0479387251e7d26ae77e8efb0e4a3b5a4d4c9290a0d269e1a98461082d268e49283ef00fd26863d186f4933f0584014499d933a0a5c13f8e6e933b39dc1458f769337543c60b415d82c2057401449998a0a10024cbc6f50d7e09d225cc4b9253d26562c893da932730a492f499191fa0362453c1bd248d18ce1aa812903a5093e58b8b1b049e2c7c90288a71495093e58d83a3099618cc57994ff24862c34436889110622c441278a4b2736572c59048a7914e092458848a7899620c444a88850ef6229c9198b0c931f23043ec498d821e045c344495b93ee256c727475d924e1d721f9c3f30e22586422c44f184c20c9c2784989a34a178c21949858b1e536a4c1c8f713031a2411f470385061c0a4bec1c5226e424c31a845692eb46dc4b8c13508d525ae408818103a5259636184db0de9257e4af89651d4a1244743496588f211ec746495f98023aa24acc70b06561d4a4a9c07903a5252e37f831925b525160f381590652067a49fcb6316b617dc5b3491f854654ea48cc3fd07f617a428248f9a68e1aa22e1c58903f905460a885c28b5b05442d648d582a2235224cc151093123ce0a88c1e91df05445f744fb82a213ea46dc1511f3123660a88dd691870544aff48bb82a242e2452c151164922360a88cda8c77054431d486982a24942432c15128c921860a8957e90bf054448c485b82a255e2337c1510cdd21560a895d090870544aec481182a251ea401c15128ed1ebe0a8916a8f0b0544936477d82a24bda359c15111f119560a893008c930544937454b82a243522a4c15111dd151e0a890be894b054432a443f82a243da074c15101d1105e0a8878483a705440e9437b83c645da149cec305763ad2123c4552541073e0a885c3077d070697f87ae836f169444f4151989605441e2837b038232cc01882930a92137c369919d048e43048f286490b1a08043fa88af036e1a540e784171a11073e1e4941a836f1acc32f83c91a5105460db8d390a8e073c29e853f02a24d748ce4151838232cc21f8811052632cc7828547039e06dc69c853d0e2e054424b829304b21fdc3df858f00624c9c8748cbd21824534643443f86f6070465980310526348c2c682010fee1efc21f41cf99660a4c2018edf039e00c40e08d230b1a08043fb87bf06f610fe12390e91a11073e1bd81c11006350465980310526163410087f70f7e43a469341518cbe05420e0ccb3052606dc69c85470382467442181cf087e346476f84030a7e501c0cc8d4d0fa231a20e7c547036e34e48ce885b10aa14fc2528cb30382210c0e7854b0de2569c949857707f2444c3be485b836e34e40e785470e8e1bc42a095a70d5921562018cb303824674421877da15a0a4c3be82470de207941e28edf1a21210e02280eb1a6d20fea508b10894b06dc69c8547283910fe1e2843f094a34aa41bc14d2bcd20be2668bc690230a4c65f8d230b1e4c9a3e2c429249907060e781c10f89201e2dd8580900b15c435748038a92152ca1183d10aca4f8a3f1c0312622211c23747d1882a27a23d9c4730f630f343da446f80624fc2149c2930fa233f42378ce9053e32a2237c2930fa233f465482a318f609ec3be87b319aa073c16892c105c20dec14987e3198a1ecc66a87d119fa32a41518c7b01da151c2a4846f19e609ec0db8d3923ca355c9af8ced19f21ec462d47e385261f4467e8ca9054631ec3d98cd504f6073c3be82f505a24b023e9c02104511f468ce82930f6633540e7877d05a242623d9c2930f660a1465447b38f660a2c1498ca88f730f2c27247b385261ecc63d829319520a340db8d39278e0a4c67e47b3852633a23d8c47f100519266288d23079234b2149c293193e19241498299197d19260e7877d0b261924378919d2a8a1ec2324c77d039e0b440e781c10f6204fa149c27b036e34e432482930f661d2c3e8829704fe1ee463b47d18c920a4c0db8d390f661d2c13d8c71050232943dcc66d2c551ece3d98cb9053631c23d9c29705323272324c77d039e0b440f8827b036e34e42a390c10f6219241bd824723ca1ecc14c82911a92339c6968d231a0a0ddc07692c10b4a163c0cd8d5704ea0bd42a0853f1aa2196c66887170806175c86f47b38f6219240db8d39218209ec65a8cb9194a32bc14a80ed258211fc655935f05c20bd46ab8c551942200c65b47b1836e34e484c93c719b2329413e8caa8eef0aec522476f8062230a149c2930ede31ec1488c7e8edf0a5c14e8ce8852732a4638829319551c0e15d87b28c930a0c13f8cb88afb09fc76f44e78b560f0a272c4a106c61ec49a544a59a6e0f2c625400185c6000221fc5490a96581a20bcd110792312a1b1c4a107510b1e58e85111645091e2a4854b07aa581a0e4c58d051a35aa0dbc1b7039e07040e486f1028507260e781c1028606dc2c98363048e151c16386db082e1ddc3b781c1039246748dd8aab0b7610fc3a48607060e160434f87b919b232ac1b69266887f06dc8ce84a5048e142c3bb876f087e1d52252c37b036e0f5c2cd81cf03824cea21fc2ab036e)))) (q (q (ReplayFast.packedGroup 6 0x57a2746c3292d011c9e3c7872699030d346404e8b8a4e4cd2743c31524710c5e18b91fa9cf318a4a8c4a038806280a736d13b20d139a67e18fce9cb719844054c91849a003c648426b93d609aa727cfff1fca125c73f4e4da496406a725c2b310420ada724d0511c6e102480e4ae588fa2b948144bb59d9a1ed47d94ba5a32614225cdc2cb05a207e45194917aa62245a5cccb21070e22444368b9b05ae2e949388b9897372ed49388b9a97a30b6416a8bd09c7f3f3c7d984111f99370e81990490792370a71ec0190de938c62038fc49c5f03d40e94e2984d20c1270bce9b092e41ba1e3cfb3078e3efa47ec22f11f9382e0108161281d382618082b49bdf15dc2f58ded9972105a6b5cd6b22fd32464788c9095c7468c57191cb12bd2b8697d8ae0985f04bc257805695c330bc290852315c137865a48b6505b22c4a6eecb651baf2d2416b8b289b9f04ac6e6c4db0285355e47884169a3f2d246ab8d1e8d971b2c20b4d39863a34e26a7cb231a9e2c42677ce0b19dd0c7618e951f16b137263ce87548147010408a80a29b13009c5a44d6d85660cbc13c4d6b8ee61b2a6b4c07b07f5359e3908db49ab7023404980289aaf2a6418d8b129aa321549494d279a4e13442698b6498bb0c4462e4d4f863e2a426a6c70b1965352638484169a8f1dd43aa4111822204640144d2b96ce0c7c54c431d863a0c6c5544d299ffa383420a8fe498c31dcc6304b8b9a5234ac2638b8a9a5334a45c14d43822e043c0144d41945e2c4269eca2f169534e65888b2329da2a4269bc4c52252266a3c3c787068934d6afa8ad09a634dd41004d2f945e2d22496cb4916be24b45ae4d2da64611ac61b4d2b89a634a62668b7c9a4f2d7426a8b829a47009c5884d1fa93e2d2268ed405169134665b38b4915321f545b04d15a2262d6a661c41d19853446a8294d89a1746a45a548df838601fc46f4935926a281a38ac71518451d6eaad875a8787006c1e14cf3868a0d045998cf29a1321543544935926a346a363c6c718c9183e3078dd89a0b52f47e64cff80fe24740b0834099fb0d4c0e94cf98082204267bc03126492fbe0cb8bef06892bbe2868aee95db01543598aed0785015602a812b078533ce130830a99db09ec3564bef854a2fba675c5650ae21aa2643cc87121933a67778ef9079635d2673c27b0675337604a802899b717ac112405186e601423dcc4750f7133663308efe99ab17ac20b4cd199a238225d7c299175d0ef60a883bd03a533462078fe2999f304c56a8529198f493c5f84cc582561b4265fc50b249d0bee6028cb506a616b465a82fb039d32f6ad38c28997316a43684cb783d22b448df4cb5844a088c2b7955e99671e743a84caf90aa1e1415a4cab8cea0aba654c6050c1223ac5c349eb93d626f64de82991d3d329642d9428994328cc1664c9f833610c264ec04514f5326e0a58682992b1e448d89314992317bc2c04c8f80f208a2646c5911895321e020814093cb27942174c839b123e341e48f8698ff025404784ec98f7164c399886095b70c2c3878ada98ef394c1028cf500b6394c10283c919e92b4608b8902957b2b4455782d5157931c62c895cf24121d0c39b8860926b010449a4c6d8ef61db437a42638d9e098a389c70f0e260d1a634c5ab2ba931961a9841715bb10fc56e4c618bde249a62dd0691b660f3480f4c558e1e0c2a628cd91079a3eca621c7731885285e50b88a4989723bc3084c058bd63012621c5ef146530e607889ae986f1c54a5f4c35886610e41f685409867165c9e086109853216c0514c1f8c1a181c5194c098af615b43084c0585fa0892600c66f23192fbe185834097d70fac4004bc982a20f025e3c021018d28ee42a86af0aca1b42467c6b9119d1ce639c8a3a972353942334b879466105a599c77305f20b3a592c34100c20cea576c4d902792ba63cd884295cf30146034ae58926257a571c95f092e468a56fc5df15bb1c3c2c046cb99d61b2c2c04ab38a522aca544c6b905aa350a07dc8dd01f51446a0c805e89c7138c286851115112b6e3898580959307ac4084ac59c52388c1e48d5a956f13cc9f34aad8902125c71f4a8d8caa4632542cdc91b9e11fc6e64a3b8e8a105a51cd2f127cd28de2d683be946b3a4474583c91ad128ce36686c90b0128b63998416945724a44928506945308a42bb8278944f17a420b4a238da2105a510c5e30b01287e3a68344943b3b2476884931c99286620b830b0f0a1b4250bc2fb03a5285611680e306ae1d0c303860d0cde1602509c7370e86105a508c10b0ea9283e0de81cb131a04ea506c63711ee4b7c1144a0b80c254d225cc055097128260f1819e8c2f185c3828580940f04dc09c81d2940b23bc46186169407180c88949ff80e212ac11149fd80de026a4fbc9d90c2127ce1bc853e93e31a8c4f7c79b0ea127b60e281bd034506260c9818903a527ae4de8e5493cb01c42f69181126610024f0c77510721d4a4efc29726ad0e2e2cb838a93bb078c42949b393663ffa4edcfef1b2a0f247f249d98d8215224ebc73b10a90ef625b83bc93ab00544d749d3aa9223fa3b0c85b013d13be38586090d821292254c91d03a5129e07680288363225444888851112129c2548761036213ba4e8c8eb0e9d273e4948874939b0d4c133885b0051272659b8b0d1622271e16b8b20938b) (q (ReplayFast.packedGroup 6 0x4d6c24d91f5217632b421f8801005637bc51b8a8b09621c5c3b38ddd04624e74a6642319dfa3b8c72a8ef7090208c2621ce7f1dae3f940828ff68ecf3f2473b8fb3020a3b322a5c27b048a16d42e081e3037e06f40dd81b903aa173412586590cae194c126800f0282043c2a58c4323ea349c7e58e6d22da0abc3c28581144e17a46598309186a15143b392cb111945b60a0824d001e190442a8aab0b0246dc2e991791bb9310e32b843321a2349c54d8b4b1c6a41a47fc8ef9209e0c7c2ea92248a97050408786590cae194c126800f229e152c050807322da10bc8fb82af111a310c91951f78cb2195c3298855189e1cc46484d399a723ea28f9c099012223728f8c13509bd47b609b91eb90b64ac28f0c0ed10c9477e9b28b5aa3af2d2459d831316cd0f0e1fb83c2a39f2ca462b8b652b462d228e5cdb508fe36b28e4d06309023a72871c1dd2b452846126800f142134666c983cd1f79287608590e6928f09ec12686411a32525462b90e3143a4e744a344fb896213ea871cbf31502438c60e466596922a645b286651625334e00e80c701e127564ff89d52175329e653828519a5471e8fa8430a37b58cc29e4cab826646f2462ccab232d08c611888c4a3830a7c7de51bd818656728ddd36d19aa51428dcc28f1ee93f7603b83fe909321241c748df8396237a7d8ca2f1f613f1e219824523e93ec654b808714a120ee97a88c1107539e68c288c11ad125762a288e28ecf09343208a9b12ba2dcc4b08b75167a29543b38e789c633f1c7d884111c613f1e7dd8fdd080a3f1a363c24d001e4ec436391a48463212411851b19e0a407a7ebcf35221641f24a3c9471fad46b67d98edf1d9935b66b682b6a357070c7dbc1c500ad3ec67dc840b1f61027642d809c98d731ac7db4d619b260a8c6b051a38b124dd42e14a8b90aa313a541ca8b15053af675e82831dd946767ba8ec9051a3ef28cbc2af27920ada8c5c403231654b40cc8e3ea31739a4220952ca2f3316c9ce94c0a2ef0f04b03805307d22002456c5d711592a2e26984c715150de629f8c0106f120be59084d3105d22ae03f8907115539a67348fb2a2db0934007835318ca1dcc6488785060945ae1558db89d0f29545b68a9b16de2dac58a8b3d03ae3a1a1b7c2df06de0802848c42d014135ae3658d6b0e0a1c248cc4ecfa1223dda5f3cbe71d9d28ee51d8416a29f3a8c0a0911700e207a464347a583d61e941b6514d897211628a5c1eb121944ee318824d2bea4ac2250d03f09424182893c74b0a8944960cb822f129d448e2eb93b4a22f07dc020807126da23742a5510d86d6301420b5107876a015a5e4c5ab1791440e3ca8836843f087c11f50ff882e200c31f482f905e2c8287cc63d0eb2031497646298c523a5287bc8030b0143d60cb80a0a1e328cc16845af826a0eeca3685af05a143a66609527047d438631e90e0859b0b3425c82caa1c3031411f50d5a4ca1602868c65722254316b048432a0b3087482c50c384d24602860c5930dce1bb43518c4aa17f179c2f58546a17325c49bd4faf9f5e122c7d350ad838a08fa34cc0f104f11a4e02295848ab71a642ad8692a1430a7c7d4509f80e2424e11c956ea1233f441468ecc8fbf1f7cae3505b8dda1b9c82d50798cd21cc4b15505b8a922154b1550498c46480a7edc0f506112f9e5f38ed9052a3c32767cecf1f5a0a7c7ed4f7f8f46512a682cd051f653c5e480845095df148c2908aee9827105469d487589ea13f421844f7887210cc27b887497d315dc78b4bc198262fc418f8ad497572eac5f48bc09caf3dfc1458e7e9c930a7cad749b393663b5a512ce57144910367249049081941663448516a0af407476f8efaa0a3135cada4cd999b23b02826cedf1dcf3bdc23f8efe9dcb3bb477384751dc90a26144895a9933326422a504988264c321d7c3af07d216020cfc1c3033d40a64928508a04b24a428250178322061c0e94e2f8ef6310a572c56523c12b8e13b954910c903c60788e2e933309e49bd85771331257e571895f092a2b92800c59711de1cbc3084e83a8fa15dc7414ff3ab1619b467ec0f501e233f41394feb944e0ffa101cee3040637627c6cf8d1df13f8e00c8540874f0e9ca444d498f3e35227ecd54910a9289e2f28a269f8b50145db4fc389e611a27d2d3c12c693e6682a84091c75103670c840d20213e5681089e91dfd3e462a48a13045d3e364f4901a9f030d5436288ee9efb15949e94f4f9e9e47d2695cd2b16913dce3cd8752970f0d545c34f719ff638dc0b68e9a9edb406423d90209eab17ac24c4f518ade159c2bb89889e9f4bc43014e098bd64b3c70482289e931a8c3ab4f2b88ae3c763bd87750cf224021d3d0e1074d2ade2198ab708713c6e23c90769e2f15a43084ef3a0563b7c7844ef1ac0210c276ed01b1dbe3be275bc90108ad3ad62cb873b11de184a756c06114253aa65ba8b1515361f7459e419f8376067a4d3c7a1134d1dbe14c876e9d4b0f2c87444c98a5e541a21ec4c9087915ae190856a91031e2c4404ea3837a47c242fc1e310bd30e60e68c389417093450549d38c9e274a714c5892c811d9e293876687bb1e4c1ee470f8e1e38a274ac1db22950fce31a83f292b31e7c4ac45db8f22176a060c12701813a4e279841b0ace0ffc010856908d918263048605049a003c2c04e9183e6) (ReplayFast.packedGroup 6 0x152c69b8989096a1964329824d001e09ec33284df026a20942e085b512a63774b2191130406238c5ce81fb0a7e151463987f30e2e22a443983f506bd21ce889887313aa00246098c6293ab093400786410d96073c2e994cd0b1217ea4a9c24d0c82462c51b4825849a003c4a98825230e2b424a9ca0316b62dcc5a59679165522b65fd8bd1176520fe03a89528a9712d401585cd049609340508d37107e152cadd8113026e137c04f813510b62724678443f8b9a00ac21f483f8282425408a86c793923f2a332c02b0b9a56ea2a5c24d005612d405085cd087d12d601585cd0496196432b86531a6e12d4add8115022604342a58439086626240cd853b026e137c09a89c91f5233bc1a9877d135e1a248fa93128a97093400795bb022a100c32080910332321c21784df0cca04d44e48fcf1d9a36444568f5c896b17340158d370ca6195c201824b0cb2190425a87670a9610cc4c484df026a27247668fcf173a16242e085b5048a07fc36387f3202a3d723b3cd370276467c85b936f025627245e48fb31f7e36441e48d1e896b17340158d370ca6195c201824b0cb20934007864104f620fc21c850b1f8e17042da89892b76137c09a89d517621d9c5cc834102161ce425a86ca9733196432b8653049a003c632832f186a249a3b3c5cd09be04d408786530b6a1704015865917321d9a5d8c4030cae19046318cb11a76448c664476789be09ec20186590cae194c126800f0c82223415788551a12160446a84b58ba612d43b34b99826e09340078c650c9212d40e2816100ae2b4251bcf5d1d9a56547e749d596ca375c68e4989a692050c8b791291f9604a45e483911bb920fe2e6802b1a6e092c12693b30b6a20fcadd913b026e137c1df91eb026a33c40048c491a4a377241fc1412692050c8b7913b039e04a41c88ddd1f95199688b823723e910fe08a95ba86bf20945684231941e08fa0dfc0091dbe32c2015c5cd0496196432b8653049a003c0f185c10b6a08c421f833b18ca1ad44c484c50272199401580a1037e2dcc52a8c512b4106fe262830d11c636e41358d40805719642da86530b82093400781e3049608c421f833b18ca1ad42e68989098a04e41a2870b061a09140df81b90cae00ac56d87850b0232441f483db06be10e42858db909be09ac09a8b99107d0d7e32c86570ca6108c6a88f448057100c09c84c503c60d1438b830d037a0754126864123ea4e4c400842f0866142c6dc93b306be505c1df802b0ba627546448145299a52b44a3820093ab46a45f98bb12b362fd221fc2310b6a17040f181bf0372173412586590cae194c126800f087e262432489d50142137c6a8813511e6272475c952d16292756126800f0ca619640dc85c10b6a10fc3248989098a08c40f181bf0b9a092c51b8d3919de37844e489d513b528de32c86570ca60934007810b1aa232ca324c64921a9262611881e30b9a092c32b824d0282262451b8bcf1f9639b4628cb1516e60b645a54bcf933604d44e4918b18a22d6a51bc24b0b9a17042da82310ca609340078a371a4e3f2a51bcde113920e444eac135246645dc51949898282152e12684811b8d10fe118824503c606fc0dc85cd04961964329824d001e47d421f914f23e2275221fc6570866434458a8b5b16e62d2c16c82f2846316d42e081e3037e06e40ea85cd0496196432b8653049a003c320827b087e152c1188989098a28dc38b810b065e1ebc26f81350d9612d42e991cf299a468ca564a37898a0c34126800f06822b6c3c28581186a15144c9c8e31a792626118854b087e0c3413d85b50b82078c0df81b903aa173412586590cae194c126800f02820a9415591b715b60d0408590e70a1626246938e6d1a15262638b824d001e190420189891ad6266c8e78c5b298217fe2ff90e50b85262620185d31a4e38d483492251df108c62a5843f061a09ec12285b50b82078c0df81bb0372173412586590cae194c126800f0c820204050848108062624262813913260d0438b810b0f5e137c35a81350d9612c463084b5111a174cb0f80730846026c01587670461251ea1087f2846309ec32b8641128e08c45178edf179e3cbc15d8f8493270934050800f065e319456d8cf30ee61e141538a190b02324425883db08460fa44af8b01153e2ddc4c98b849313078c12680a108064ecc2a5843f04f616d42e081bf0372173412586570ca6003c0a082a5285244ec03983bf085e0e4456d83410e72318460b8edc8a9710fc18682450b6a17040f181bf037a06e42e6824b0cb2195c329824d23ea20042a5843321a226242628d3c9313093460291f5061a003c0a0810f0556262419790e7196a142c1c88cc69313151466789a911b61d6c6658db1079a40722a5d11726b605fc1978a8a887f09142da85c103c606fc0dc81d50b9a092c32c8653049a003c2a584c5027232bc15b85810cf610fc4c4926523e219ec26285b50b82196432b824d001e473c26f8c4f1422235428586b5096a3f5c4ed4989849a003c2c091f50bd6262486887af16e6295435a8c94887f16d42e0824d001e06fc32986590a9604e46578581055a078c0dc85cd087e499424091f111191d9ea66939d2959120600a9498887f078c12680a108064ecc2da85c1001e06fc32986590a9604e465785810ba60adc13d8245037a173412586570c82))) (q (ReplayFast.packedGroup 6 0xd5e30e861f113d0b061e2864909b209442108ba70a160d5c26284030be2003c2c885bb1d02181c3a085350b021d9c30782390f0a0abc75c82c08c1f1314753827b056e08c412b870f0c36183c8d6908325162712753ca4705830b045904e818b220d5c5f489730f4e1504a9a940111de08fc65c81c512ea2eba5d3c25106ae2e9c4b14e7d85323e9a737ca471c252f7e5ef8cc89cbf16444034e578c9a1c2492b94089a4b34942b4919299fb0a84a528eb887630ec467e4e4da0423b7c77f412f8386072c09742cf94660b3a724c3612a69260e13489829c273f9476f8ed69bef24740d24dd785a2072c11f4da1964614a45484c99a126105a632cb23163253ec6324c1188622fc62f0897295bf09d47ed827282df05bc7b8468f81da1a3a502d08b1f791a3ea528c1104e11926324868f0c2a42cc7518ade8d1f192426c82b7022a0284331919327de09ec1e2800f27a244242c888ff07aa2fc43319193027204dc9f7810f022a4f3430a87410a7e28141bc868f0da207144824bf1881a2fc45b548df88aa0942167c8df059d20f654b8aa5107a28fa601c08714ad2ffe2458e7c97db178ca9e925897cb33ec050927904f11f4e3e98416979f326487046498c9217c458c8a4b162a2c7c28f8c468c9318542ec8bcf0cc6185475c940301da52942c88cc10c9246143b581c305a12f168b88bc4979f18542ec88a715bf09442c890e881eb09d413980f5230919266609527279a198c00782770c92071456f4bb5aa822c4211ec23d2a012e0e11d8250946f28dc7e24aeb961e2c6c58a8b19163a300c5864adfa1d20942565cbb5157f2e0c7e84a7d9daa27a47de49d5898e2752523ca471cbe0a5414c8ed68aa32fb45758bff0aa230b253bd49504f1291e72f90a11d9926c60ef950a90972b7c1844387909628ba160c387112a23244d88ba905822ee24e5cabf15d60b5c5654925979e3682347c117001e2b444928ccf00ee074c65d8009189232c41bb87e28c1f183c76b89e91fc9183e347860e92b7256c590414d939605340a582d717c9241e4838142923f39dc7e88ecd123e3eca521c0f104e10c4653e8a4314ee0c445234dbfa15a49920e8c1d10f0620026ddced71b2a3ffc68f8f269b6f20042298639078134ee69d849508f63a5a0b8c901100105be0b8816e9ad734ec83084831d3534ee74f906508fa41ba69ccea72102120c8394d259ade056c651437b86f6423402b4d1f8b1a4c9a4dcc0ef13713476833906b08f6417a685cf611a2e3c4a67ec95708ad1a3e3478fe519e711fc7fb4cf186a609c2667c925175d332e7f28bad1dad33267268ef897d700a44ab8bea981f4e2c0fe485990b240325edc03100b12f1e0048d2518912b6649392be95ab31a4ada95ce82e305c40b98dca904b1cbc39d88608dbf36fc23f8db68a5b2094014429d9cae0a741428e6e86f708bc5ed837a8a371e4436f45158a2a146656a8c0b0a32303a28ac5151832146c56b45158a2a14b456c4811a23a20445e3811a8d1f1a3c7f642b588d60e2415a4cb5985a13346134cb38e7632be7ec86ae9947464c6b7857113513256257846a8eff527c5db44bfa2fe1dfc25f4287850e39524abc0bf12ad0d863b6836098832e742c68201267e07220bdc76b02f52f765ee8be10d7a3102648cf0108fe3c32347cff51c25034e069858b0d1d063e0c7818503a531968108eff1f3227a2631c5a91185183e30787b51fc904be03f812e98a3163461ad38b04010dde9f9800886e30dc41bb901897bf419c8358491203519ce5ef8672982723ac3a94c118cea4bd2601c5150b612f4e6018bd318210e26337919286ff0dfc1c44c11aba63bb2601cf0f1e063ba25e7cdbb1b3a11ec6d2437f86fe300c2488bce98070dfc78d902e97bf2f7c24284871fd92f7e80384911fcd12fe09584bf08e71dac5ef430591821f641824389aca60e24819847320f519ce801900b09163fa2182c305060619cca694bfb9f123a025fad06120de11fc80e498384ce260a5f8d057209a3db25efc7730ef61b2a5edc1a502ae23ea09ed4a5187204f207bc0f7250d2f4e24884791e0d222e1a7888a86470b84191416b850a37dc7a98f931f423e7c01b816a97a333f413a4bcf88f6408a4c7c98f26f526ce2488efe86bb100c1ae853f08190a864d98e491dfe0a8472a4bc19782333a5ddc8fb23291d860c58760909321242fe427d84fa0a4465144ef8c0a13ba5d9c32715a52ec6695892c8fa717ac18087d311192ebe49485088057172c01549a78ca6269a556cbaf146e0b641698bda950b2ab45424baf946e2f4c16a8bfe955b2ab49248e22974f043408981850d12281a5ccc01b28111c560b2963304ce1c523f2cbaf0fc92e0e7d9847f1f9129fe3c891af019928de5908bb705ae2e9a508c8eb0ea127565ef82d3180526260a881d3039e02fc014495385822a4a439c79d1421209646e80568ecf28cc919443d962a2dcc52a8b6d169610f45b5466597e2302c53f8c11181a10f45dd454b86820a9461b44b59ec63da47b7443f965e2e0c16b8b4e87eb04544b1435f91ba4652179c523280900ae25a802b0b9a092c32b824d1a6e26241af95bb09be04d44e4918b16b62dcc1798b4a86bf10fc32b824b0b9a00ac69b8989096a09341af876723e227248c58b1515362d2ca708b2a86bf195c12585cd0056) (q (ReplayFast.packedGroup 6 0x2ab471889928aa307a405a84f7098a56ec37886eb0de607a49b7813b0256467c5e495bb0b8a16e42a881e92b7604ec095936f049a17ac13d82b303f211ac63f89c3127e15144af8e788bd709ac58945518aa208bc4ed82b714220c722a8d36f049a0c342a882b303f231fc4e188468aa352b40f4813b0256467c85b824d01920d1419d87870e1611ac61c95c10c36142c7b68d631cc6051432244f787ae56a21aec24d0c2a302463f41758d461834781414d8a7e1d6c2a88791132638fc4e5814d242503662cd960881731b6c66e875a816b07a406c80b9016e02d4ade91bf228a44cc68d824d23ca05d40fb9501047a47d49708a0315a215bc2b385770bd610ccb2888bb029e136456491930eb614fc4c94175849a44cc0f4914501b202e427b8acb02ea13642c880b7016a56f48df82490b760d745058ad10afe08bc1f08c091972284a1aec59103d2451406c95bd237e479405c80b52266346c2628cb306ba287c595884b845e212a1aec4d9098a2cac6058d2d08d609741ae8c2a96570cec5238c249597164437586f311de312c2dc863f8c7e3e4227bc24909ee136426e81e9228a036405b95bd237e479405c80b5226609345658ad10afe08bc1f0959119723b54251c43909452b2e0f485c709b213741e2914501b256f48df91e5017202d405391331a360934565927d2ca21ab42b18aab0aee3f64650873d0872238c48c850316552b2e0f480d9016a56f48df91452266346c262824d184e03b42358c2d0a162b2a5a6c57728052b2e6138acb139248cc3b587730ef62194184830d1e0246a45aa8b4d2bbe2a5a616c43911c624642818c2b8eb6264e5fa8b6a89ef09240ba86f30dd61bc40f4914501b202dcade91bf23ca02e405a91331a3613141268f7118562b441179591061a22ec76a84f7132530ae61380ed133b267413a4c2798161e1c75c8c2482eb07a406c80b9016e02d4ade91bf1a36093426f96372aaa09245688f71252635a4867878702e930965da8b191522474c58841759d7205d2605c787060501e6126814f04860894113835300f2281a267cc0b184a30ac61384cf18593e263a292069eeb19c439c499f826e07dc0748a07133e2292774ca2f1dd13dc609a95cb09bd3db65c09335153d3da65469549180120162b288049ebb42dc8cf8ff30f0d3d4e85b919f17a21e1a793c70929c93c6e8c282789e1f0b5c5a64f07a10a10548194f03845e23ac7b94f01945e2d3a774d1c5152d3b5639c854b0a813a9e6ee8d889d1f148c3414da1863a36848d48b10945301e407882ff145132ce356824d0b2e451c6594e8182de0a8454844c3924e130a6a7c3c91d1d0c7618e8d4e9bdf4d341c84be198ae46446954bc3811e025446e4abba54237ba559cab30a4a2aea559cab317852ea616982d917c12b9e8d48ae6938f271c5d44e79a3623bf2423ca2f16b234f454b914916a90e4e0198393108e01620bac9c902e935a6b1b94a4933b55244d74701933a1c02663c4f91ad1146628c8cc6862b2ce418a8a9698830a346204e6f8f0e08ba708c23f21c2561a668ccd11c21397e7d2866316a539363b9876920012aee2938aba8003175c0004def8ade0eea0bacb1f15222c44579862303b205d26a5c289060e2ed253bc6150cc6330453b429d96a21c3a143c29d1d820a1c76b470faa6a48243874a718d7229c26a4c5091f6e40a267fc78b0aa92cae5958a9a82db38e474e816d1ff933c6201854496a74f343688eb496a34f3433195270da2284a2d8cb51164e2d4c2d88b389903376471d82a31b9526be67889ae8ec30284020876096db50145884b2b96562dbc5b98c8116d933f603680c6995304542a24ca7933a39541408ec0991745bc751807e98fb3ef41468f7498f733ac9c28bae89cf139c1ec416b82d63fe24c6c1bd0396263409f4c2198420ada632c0771d6d05ae0b58ef898771efc645450f8a1e149461d4c618522470261ec3d12c7527361aa89cc913f07dc44f4c2fa5d60a8241dc603107509f613e8ca6974f180c73c4ba581864a725cfc32924d1087e1a88d48817b02f410f4aef865631f211ec5e70479129e0fc84a6944307dc5104a01801e0934500430f861e003a576c01b19fd0efe57683be85870d2c1614a1986a6286207dc57f01f5081e1478206959324a45d24a23802230ba506c77b18c127862f38dee939b1e74654496b8e7e31ea48fc76d13c1227e506956e8e2b07e44e644ef808225aa142c34d25690006142800089c70d4456442cb86a613ba160c2c10c921094215842d09b2131420183c50e2a09040f585d925ce0db45f4876929ca227c5238e6f20ae393416584e30e46144c2918c3d15f22e7a44fc403078a559c8cd92f5021a09dc75c82c720ad1c561608649084a10ac21684d9078a003c128859107aa392406087150902227c2f194011cae46843b38469056e257c556891e913f260411f8041114d1c568f9885f23350b061eb82c08e1f2fa441687a714450b2e5778d4a8583192416081eb231e304416081eb231e2fa41b6876b09b219242109233059615043878715232d1c3e5f4860f078a3192307c27b19f90b2e5f483c512c60454a528eb918c90b0616086490862178412883c5001e291c16585911cbe392430782af218608c2307c403139246b2165c00f0582192421885e1025248cc16586711cbd) (ReplayFast.packedGroup 6 0x11ac15940b5910e433a047d4fb20ba2c8a03cc5230a422aa2004c0b5001201e426d84d901f501e60f480b501aa00249b6807919f2281c49a813704864d6c9739417093647d450b81650ace023c26e89f128265692047c4df00f202d4004936d01aa07a409b86b307aa3d1a03cc14d049201e405a800900e2424c9b68243093622ea03cc0b5001207dc0a38c7f1e9e07a403c936d01aa023c08382b7091201c40fb84ed055a07a409d8125056e19b485b8279060248fc13d8043024e424c9b6824325ce505c2b785670da21aa420b873d017206fe4f39056820f023c05a800903d2467c85b80d50486505c4ff857717a1023e05a8009011e090c9ad941702fe0cbc5d1408f83d2002405a8071259e42dc849936d068a4e4c08380b5001201c40fb84ed0086051c63f8f4f03d204ec092919f26da035412192e7282e05142bb87011846023a0a6c12b237d051e05a800900e2424c0fb80d503d204ec63f83d5028d041e39f8a3a80f302d4004936d01aa07a408381370d663d1c05a800901aa041c0a683c509b601e20a6c0b5001203541e2824300e22aeca0b4107878a02d4004807121264db40f481070276049409580fb0de21bac37988bb180246ec3f48e090e1609ac621836d063903ee126814f01f5051e0958127024a01c4a3694b50972051c1238bcf0ae246048c6932321e6137c3cd8544828f4db40389417254215bc1df4107816a0024a09856701f7090ca0b40d7970a2d3c5bf87d5153d02562678bf317ae307416b8e68811f07a406488691632358c5128e63009a33da004c0b501ae02540209151026e164427b80d503d2032407d827b021e282c400808f2ac230a48c48cbb001232c45e3858f028d023e13d824309ee03541268403011e24f408384db09ba2b2c1dd8bc7037d041e13d8591049a17441e284d907aa06fc7a38cb70afe08bc1f08c0919723ab207dc04122a213dc67c90a5223a21dc65d80091a0e32c40e8840323122f1c76f8bcd04fa311204ac0d70b2202d40f4824d027642dc8cf835d024a0254a9781f918fe29da04ac1e9027604ac09280b501ae0d748cf90b7049213dc04081090b220354126809523fe198c9e6952711d646347a98bd11176397c6a582a1188502568cf808f012a31fc8fe8e6e81af07a405a80d509ee035c07d84db09ba1bc4083827b028a04dc02081c7029a0dda0e3c0fb09ba136c06b8137016a010427b81e9040a55840e38c28840b07a405a80d509ee035c07d84db09ba1bc4083827b028a04dc02080c90806023c12c80491e8e0814b038783001232c40e88a87249633dc2118d6f1249096613d81450192129c65b934d0afe52b48c9825922ba33da12cc27b04b2472c92542599b1e35f46c282bb1105081606b80b501aa281c07d84dd03d213dc26d86f1020e09ec09b80c900923d1cb03843b0806051410282591dfe35d41c98ee7092235bc27a8efa84b3100c92582590fde1fdc85887bf17b636046da806b092236a42118db0820f010467c84e3223a041c0e3d34d178d03ee12480d7026e02d427b80d503d203ec1e283d5038e3d1c2a8827b055608bc568807310b632ec0048cb1037e163c99391188aa333e443b80091962100c4f441c781f60f1406b8137016a010427b80d503d20514083827b038e0dde61480a3197600246588073264e44640df41c781ae02d427b80fb078a07a406a8107029b100c13d81450192081461f8edf1ae9041e0208cf9214a21dc1aa81c706a6002465884030f0e30bc76f40fb81ae04dc05a804109ee03540f4824d2c6e03ec2c9965105560aa42e8810f0b5624f4037885b178e2f8468040fb81ae09347b89555026e02d427b80d503d2051407d827b020e3d1c65b885b197632c45e38147a64e3122083c1e9016a035406b8f7101f604dc02081072ac230a405191890f0657d2083c4df095e035c12681e9016a03547b880fb021e09ec27b81452aaa58dc0a78081098a0324201808f15a201241dc8147054a041c13c8a0705c223049a1814d028a12d41028ee704b21fbc67b887922e636a2102cee31b361914797414d8192053492583931ae9053621f8fb2828f100c13d81e9028e214c0048cb106ee492a0a3c2af061a03f40a38ea71dd23c0207dc04119f242940e383530f0e30bc5da8d0081af092406b405b840a33d402d8e5281af07a409d8125233e42dc05a84f7098a154426e83d501ae164c2dd814d01f60ab4a2a866d1e3503ee2c981e9027604ac9b7919f216e0a9c07d91ff15b60d0459288eb0d3e1cfc6f640fb83d204ec095812726de467c85b808f012a31fc07d96291972018439f8a2c829b154426e84c5016a13dc1ea80d726de07a409d812b01aa1224092919f216e4a4c7ae958b22fa05343808bb4829b1c0462140d7a33e07a485b80d7045e0adc1508c7f029a142c2a28a37230a2ed4727414d8eae0c745598bfb146d035e1e281e9027604ac092936f233e42dc06a80810b76035c15981f918fe05342a280611eea35b20a6c46b061a09344af814d0f4e0d0457082f91a5a28644c9861b1c7e272c7458ae6829b0c3419790bd0299035e18681e9027604ac9b7919f216e09341a28f530f0e15dc2bf867108d631fc06b850b0e72186c2f588a31ac6398c512804d23524ca44568abd1d162f7486e8c068bd709ac51b40d7a17a257c06b83f90eb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6c3d18ad303d60d344448795152a0d0c4698aa10d7a1aec45083a10c4618845478a9d0eb20f6c1f38aa3260e3b1226ac795088e04a48ea86c509aa18b40f58ad30f46210c5998343054a42da316c009147e2a5c0fa8ee089ab47542238ae90e161c2454f8a9515461f6428691c327962a820faca97001228fc554831d0c4a07d454a44478c5a2a9c2238a9909aa1d94552824d147e18b4553877b0f224c5444a88c904962a5c91989528c5b244c359850b0eca2a94387862f0c5a1e0c3ba877b00321294ae04765801228fc0ef84471532186c54f84d12a711c3e03c8a9e8d67002451f861b0ca64a2c55244478ee21acc54e8009147e02b40ef8765088e033a359c43b0ee21acc38747718b9e2a9a359ca9d0c7a2a3c3188aa50c361dec0ef87a915324abc550845f899a2be2223c77103be1d948ac80ad0f22186c9cd92c7112221b422383a1009e4e6c44a888500ce00b43bd8915122255a45508a9f0d6e1acc045845f0f851ace3bd86b3152e009c16b923315251dc62698a9e8ecb02b430d877b0f9218644368897088e4e6c1d084cd2ad22a82387c009147d1b861ed83e715461bf494646db84962a92359c6b30a3e2a7a359c009147e092c55282412b622a3a2b9ca3f0a4a1e2c0ef8553112e22d42b98241151d189e3118a8e8bd7289c87f457fa59e32622b1c91b13dd15463cd837d0c0e38f2281c58d181d13b60d58cc8802f1fec00b449b89363902205d01f2022102c80e44cf8822278a25cc59311f1128e3b68d468937126c70e902c8937104c2088e42891316444ec95ce81e746348c980f3027d0fde15290a4872700c49dc437983ee23741bc4075826e044c08681e303ee0de400d807510be267a1bcc229044e1a2446c435d92e2263a18ac53b034d0c0660d8bf3182a189c540429d8ed62bc20f4c79103d1081631186e083d31e545c941cd8eca4fda0c7c42b08521d5a0c3d2092802212a0a3cd3b1ad5035e5178a96816f537c41a83ce812f009c5ab4093aa462d52046d541062a2ed202dc4b3151901269c68b5880130024049810d022a016c0e6824d016e08bc024808d1ab63d1c9a483d50129012605b822f0012024c086811500b607343bc83530ee20d541a8824d0192023404b935f1ab61d4c0248f470c2a20340a28cb1185e33dc6778c44816f016c0498009032e44ca04ac6f103a1024e02d81cd237d0236899805b801207a406b809300b6045404a405b8012035c04680930282016c11784ec80b7002406b819d030e025c02d937f011a024c0f4824d0192229c8ca84ed10a6049c2bd81f90afe55549a695b3151a1bc44af82b3028a081202dc0d7001202dc117819700b6050205bc00901ae023404b809303d202da02dc00901ae023404b809303d2016c11780b7929e2eec2768cbd016e13ba02dc5c709ba0f5406b84f703d22fe4004808d012e024c12680c9061a065c0ce90b709da09240fc857f053a016c19c8c4f0565016e2bf81f9114e42dc26e84c517f20f142b18147028a2ab402d40d7801207a41268243031e044c08695bd228a26440a180d723ca0c04aaa8acb09450c060f495bd028600240c7810d022626442bf91e5049a4514121959107c208bc2b680d70492173c26c8cb90946284c38741c1955a20bc26989d4831f07a4ade813a812b043404a41078fda46f206bc19b11fa063a04ad12509de43ac47e405588e2121c832400980124d24121805480c30c046488ee480ab0154030869300aa018400481e9049a203c0a18ea322de44a409281292b7a1acc6f78dc70082092413d80d703f20a9484c84a7178601cc6db80950b8a599c53b89f11a5636ea04ac46b2c6e053c13c95b3292a24cc04a854306fd035e00481e90286092409295bd1b8e203c8948def025245bc12680d7055608bc5f08bc307264304351893f1ff9035e00481e90286092409295bd1b8e203c8948def269a3a8c359916f055e0c3406b85b90b8a31b4b3380bb17de1e6c08389f91402248caef89fa820f00240f491290712203c0a195bd008204946e38def22de03f41268ad1178601cc1bc8ccf020d035e00481e90286092409295bd1b8e203c8948def02523a8c12695552c6e31c45688bc3151a01cc6db80951bba31aa030c0090281015600481e9049a050c751814122de44a409295bd0492171c2e7805507a652148648489297208bc1ae85030db635e4833405583d200240a195bd010216ec094814100823a8c67c82492252203c1ec8055038207e42359099094e2f0c03995f528b601842a1837f01ad070600485bb03d2050c1ec80551d4656f40a08cf904f6173c2e382492252203c1e2824d09360aac93e822f15a22f0c03995f507ee56cca2d80610a8607040df449b83d200240a195bd1d46050467c880f0d6604a4894916f055e126c25c8bc30afe1b44201827b099e0dfc50d8cc8899f108c76a945b00c2150225cd1ff01462b6c59295f4893707a400481432b7a44a40a0880f1ade464c61b857f164a34d2244d5bd17864dda1dfc43907f10e4e60b8ea686ef1624910947486bb35bc7b48f890f4d0c065ff8ee484fb16b41e0425991ca2fca123c4751b39081663b89a483a358dc949410786fe041a0e3ceb11dc5016e02d877e829b01346c64147a6de2a344af410798362b5c8818c1881f740d46e283c9209503565398ece8173) (ReplayFast.packedGroup 6 0x333a436d0e12aae3842423d0311b820f24823483b907628147ef483b90763f5423f8fb89077422c23d8fb4904b06643ab44a3a4ee128c2a447838f061e8600493528f071734349802a8efb0664848468f80564d4a255c59701ae2092230c5912412216c2e843bf8f061db43bd864f1919093e5898b1714962c3458f886f163501d6127807502810d4e9278a78849f118493c81e300ea044c181824f022a00240078ea3212a44a41658d2d0652065c57685cb0e26173c1a990e11c161a4c2bb8be9077d11860f1807502260c0c127807104362e7c1a9c0090b960942181c009001e2432127c115021a01d40ac8009001e066c56995cb049e0b2c37b811303c60024007821b12190b2e0ac868f0605093e3d08461060e42644cb407582b20d4c004800f09b601d4127810d022a044c503868912ae12ac0cd8107107611ac91f853d0f360b2cae5899c895701d400484dd049e04340ac8353140e044c3448399026e1d845cf802b04a108f6228823d08a5093e00484dd02b2078c1a984db179212ac379805d001e1c4c45d82392b564bd4186824e89571bcc02e8009001e211c128407589b613740ac835303c60024007807509561df48f9894514124be41868bc9049f1bc41a9800f108e09449788713117609ac127892c90b71bcc3758c8c908f1bac4d344ab914e01d626e815906a60024007810d0226281c3448957095614dc0cc807509ba136c089815906a6281c08686890012003c4ab8847022a4c4cae5868e80eb04dc0f193e700ea20fc9708567218912ae26e84db022605641a98a07021a1a24004800f12ae211c08a81e3230612acae5868f294a15dc03a4847832e066c7e0807723ea34b4200825d0ace5822165c7a106a60b2c6a687310d361a843748d569087002452b483d8472433241ac2b112b505360a68f1e901f364c1468d82901b00dc9db4349869a0d2459347d584f650cc15047c398b228ca3c8c58111ee02f23bcc7a32ce106c6263845d0a1a06c479844bb8cbe5092045c51d15d1019e86d87f70f8e1fbc85880370baa019c1f19225011613849dd438b8e8e0e2c6a293d70bba4f142cb8617093111ce23984ba8c2f177c30b409d801204e409b809c8ee3166ca094105852e04123b2c59327b91d662c6803127b11d3e2ca870f87a6582237ec1390df91c1e004810d09011bf600491ec8def002412846e18e9a109c30a46dd8d9609f236dc6ff063247ba366c5930de2189c62746b3a422456a317c22f0f3616e42e28a108c5b1dacb324563845e158a313c73d0e62215487b46258f261b72203cecb080e3b4a304c04d0725172638594ce8ae715bc2b3929913a115363a7851d8e0e1c141a344d58ef61e0c1b08eb50945116e2d78c52888f27d412843dd8b1a0a6461a4367839645321aacc0316d50c16925902a84ab380c72382991bb507d68c6837e8233046402340d78f3a164c39786050c9e275c87b40ad8b26105c0858d08804f2a7c0048a3f03be009c26284d3098e13445538aa115320b9c095916507422a7405680d7155201e4a3986210b922a9206bd3cb0d86111c489879b123658844218417152206a4549835106a62a5c54a95410676095466b4027801228fc0ef8305154a009c554878b19fe227442080d71526092c54b836705ae0d5206bc009147e077c0138aa919fe227442083dd08b62a9c36281f501ad116e1ee8a97001228fc0ef8027155233fc44e88412d062a4422d8625195a2a5222dc30d01ad0f7618286da804f0c14552802706ab172c5534027801228fc0ef8305154a092c54b802701ae0c3448986d305b20b5c5488a9306aa09943ce85cd0b6a170446a860914221ad433d8a7e860b0f741828aa7001228fc0ef94e3112e22d4320891308b62a5c41e80d705b20b5c1868a91152604a4adb86470cf617c41688c590ed61b3450843dd860a2a9c0048a3f03be538c44e884115520f745489683152e116e1208009147e2be454743dd87ba2a4c22d81351541116e1828aa70d6e0f745498aa9060a2a9c0048a3f03be538c44988bf11221e5454f807908b62a5c06b854d152a0c34656445b89e2090454a862717c50f761828aa7001228fc0ef94e3155222544649161151e2a7c34283dd04822a5a182c009147e077ca71889d10822244444886d112a22143ca8641122613545498573152e20f477082d3061a2a443168aa90c4a2a548b08a8f08b62a8426d93cb060a08741a3916f18bd116e54f80791552002451f851d004a116c551923f26460f6c2a2920d0dc22a72316c009147e077ca71889d10821e542b98a971dc20c344488889112e13545498641107a0b4c5488a9f116a225444284470f361a8c4b28aa10d7600941d08aa3127217c499b88ed151e399c54e4573801228fc0ef94e3112220ac444889d10821354549834d226a1e542238ad3061a15cc859832b15222a549628aa3043e1ad43618aa102460904547862322b602ac45082ef0f6d15ce0048a3f03be538c4488889113a210426a8a93112622fc44a888515521acc3618aa10a3a116c2b98a950dfe18b22b9c0090ae62a6c569830d10da28fc5d98a910c5e1bf4551923f07b60f9c9068a9c8d672aa4569830d0f460d440048a3f03be538c4488889113a210426a8a93112622fc44a8885088e105c37b862d17662a44317c881153d18b60048aa90ae6)) (q (ReplayFast.packedGroup 6 0x185254dc5df0a8d2a660cb851e945b0e6c8c94865884a4422106c2bb04fe0832243ca2d1e5d0d46112835110ca15bc2bb81291989072638f848703912a5e76484151da52a560ac832903452a4e34c82b295234bc41284a8fa70200aa546c0090dc52a2e32b8876950f19f4aa8945695031afc37a4a798c42486a521c4b303a528fe0f0910a94771e744e84a39aad22e2a255c749045e12aa23dc589244207fa222c47b088a43b474f4a37970e26ba178c14b05e128ce01381d903ae294223dc4451a723a7c23d8ea0945b379420a8f409227071466394530aee3ada084c1091225248e08489228eab04243aa436782120d9a34cc1090d31216e084885a88c3042423044a38212128a255c109095521de0848876813b042404e483f821220fa313c1090c4d1b7608486dc871704241c546cd82121b3206bc10901ad11ce0848472815b042405645eb821217aa2bfc1090afd1226084848884fb042413e4a29821232ba513c1091451016e084805a9447042467c463f821218fa50fc10914851f4e08487d2871304241c442b582120ad2408c109102113ee08484fa943704248f04a1982122a2a0c4c109031126260848988933b04244ce4a1782123002509c1091791284608490be941704247f540f1821203c2503c109189528160848e4c9403042480b49f78212289a4f2c1091fb127860848a1293bb04244f046cb82121b2a1dec10907791ce6084873892d704244b549d98212281a479c10918e123be08489dc91b704244ec48c3821227da0e7c109039d054608481508b5b04242d644a58212129224cc109093122ee08488f2914b0424477489f8212236a446c109118521a608488ba90cb042445248618212223242ac10910d1214e084886490070424430466f821219ba3d9c10910a91ebe08488528f0b042440146ef82121eba374c1090f09195608486548a9304242a445478212151a074c10901d1105e084841683a704240e946a5846e55d22f3c23d13c9108e7d38fad1d8e36343d98faa84cf15042119028827f00240388a05299604245008a05027e2e8ca28800904ce164c61083270d52199c03895770afe00ac3d342679402281409f8ba328a201c404c8379065a099c156413f821201c40fb86a50bce078c8f98075022a227c09f8f550451179eae580092342050437786e90212282c2f38cd494170424352869d00e207dc113836511ee18ec3e987e90559281600486ad1586514403a91a10de20502500c00900e207dc05081e3190e1bc462786ad0aee4b7ca2849cb8a52076c92f912f1ce9124e24989ca93f70424571802119a5218e009886293f32b4c12849f180ea0cf2024c02718ba01224f7c77315b907360e687a893cf1a7c3538580895304240f184a893c73b344f48fb293af09ac9b48700875f2c64291850d004e427458e4171875e05c2246c48b091a3a7a267c1090b221bb437385b911de00646254405899e414c202906c847b4bc48fa823c93ab107cafe49d1821235424e5c4911d3d270e00491de926b042449a448389064fb21aac355004d26c67f390050fa23b624cfd419148912ee3fa88af0975235e2c682a3133d21462c4932682134d54084468f88362142231c58f007207fc3fb884d11ae10543f988a90f8e1fbc43c8ce31362118a084c1090d1d26c60eb841521b252049b184632c8214bc3c491cd26164cc23c1c4af2c0d1a3e899868e821302043c18108915b255c229447d895e3f0c0109602888b22b4222849508fa41da47ccd4f1ac90dce8c091f52c6628e20dbc373036d00be47c8e55005e35d21a8d55906a1269e58a832116e90d9e8fa88a519b655641b38416846b188c11a417582ea3d223aac58111d623bc3aa44298852528a428ce9310a2004c00a8e82934b013c99440018b1200024d1c07712ae0ff21d5c7ef0fea1eac45783ab0abe426a4cfc03b111e4d5c61d87f69327002405049918012528a23bc7f700760a8c23b483d8046264a3d0c01b132113be3c184ee8f231d243d0476180461e4237ec5e71079147e3c186fc87c30f843b343b18f061d8200fc01f0761143e28f850e90e7195c43946378b2a30f21b3c77b06cd02f631b80bc83c3078400489b086f7078c1bd42c385d60b0a4cec59320b5260e0fc898289f713ec600454b8a960d12424c5871091265e20a91c886a30d4488649938036268a4c8c01f144524c63c58930876300441d849718a6a395a4b3c22f1bed256e32b8ad48dbf36f436f49538f0647aa4a7c783194924fe2d59100927b0064ae04939836629d249ac83f044d24ce02290a287ff0ffc63283f8924b171c40349238c1a21844018550923757349d247a1a3b6275c336823917d91b4632b87a10da2195c2e785910cc6246c37b81eb216642dc1d29403236d246e09a952719820904121823f141e10f2368c6570b9e56cc2ef85912a4e246c368824309b2198c5a88b5305811b469e686630dee1e7c20b84d90da1246e2e7865712361d0c39d80090c91246e32b93cd0b9e56cc2ef85912a4e198c20b86d1123644ac37b491b8cae1644a938cc11d4608fa48ac2911dbd244e30688eb0d9501e601380790a522e12488c1e312cd23f62cc8cc291f300c401d8d6491b33b345d68fb291ab165c30848ad888a34e2443c7bf27e1220e13f8f9c90ef1644a4685d118c63df2437c01300e6) (q (ReplayFast.packedGroup 6 0x41d422842f9882e0be442948ed854a5292467ca050e761ecc55048838532220a44fc61524122fa477845d18a2e0942214c615153a1d343244191815a17420c7c009001e56a41eb83d30086165484393772712227c0c79569217628320c7d5a907ae003c2ca9377219206440c7908707a6010c214489f822a2aa2214c5cf0b76559c5c5842890e7317c932892480ab0154830847520dd10a68339307135246ac5154191801e56a41eb80430b2a10a477588730322227caf988cf066a173c2dd89a9260e419c8958b8a919f42ec775887b13021dd4a278bef0682260c159489fab520f5c59241918086003cad483d700421204a14819112f121ee056825090e7010c4ea48398e3e3fea41ac71310d11f3624090bb13011f166e58e85082a3a721b1c3cb06c51f0e2d587648acb002400785650ade1d9a3b2c0ad0ec91e760f38a948e7327c41a246af8dce27dc55346a7807200cc01f8d548c6718cc4de8d608c6735c4a388d5c8c0b0f543b2422180920c740b08c5f0b02088493245d3a0da1c8483745cd801e15322e4c79b09460e6a2e0c4cd2b8d16d60f58dce8ae732d426984c71861130e2358135035113060ef88ec88b717541ba81ff08f64b343f7441faad61302203ca2f16a90d6e99a8b62867b1ce42a6424d9ab20f2c71242458b12223c38f8946815b02b42e6802b04471a4c0a041d5880e3b22056c0ad005505b60188d76815b13142e085cb0b9a195c2da824d001e0e048f2824b0ca6196419e84c30a161f1454790af0806106c00a824508b613ec111867b083e28640568aa704f61d2c35a85d32b7607542b9816d280a29fa0b6c64114fe009c21f835b02da21f49ce8eae8ae73ff476b8e0d00ce3fc227dc1e32b75091644f8a17096215ca111c5cd067a170426190af0022339412682452aea00540098a8f08361964329824b23ca172c32b85b5001e116c27d81e5233e28345d7822302fe17246a689af061a32241d744fb8b9a172c26f44c3867a196432985c10b9617342da824d001e13ec261845b88b6137a261c5cb0b9a137c56a824d001e16d42e685c10ca6196427d833d0496479426285cb233e229c09595bb215e23bc0ea801119ca079426186b50c0a19ec50c8873061a009c78091d314fd181619e86570b9a56a421a824d001e16d42e090af0026273c12291f5002a194c32c84fb0496479426285cb143a18cc4cc9265061a051c780433d8b821734a098605098a479412586530cb2091456a85c10b96195c2da824d001e10d41f491f50b022a9c3748a1d19420acc19e82a1034e2c34590831d1496438c588433d849a003c19e89ef290d18ce1598345063a0a8441a8b19161a009c59188cf162118168f28a8f0836229cb0744ff90f617f227dd43109f6285c44f89a9096213fa205c4050815172626f88ef0a8115ce494841689df0fb44e044a9882a2eb220fca3b0d59053e3788839029e58dc36642a78b1643ba0d1cb1710a600840d180f084bb40ac4f48f0882ab2764023412d8cda0a9c357410b8cda07e4251810b066e0ce439f874b066244c413b8021025a055467d841f00564bbc12e425fa0c63bf47e78e9d020a407a12ec573080104b6336810b06720cc41398277025a0b4408583310cda0ce413b802104e604b40aa8a01034633ec3a581f91c5e166c21741a3846e088a0aac10b06624fec33683390e9609dc00a801d03f22442085c66d02161a9c12e827702aa4fec0f18a09034614ec67d425d82b249e408586a70ace078c8ee86331fe5042e12e879d0216097c29d8ad50055097e2e493fb034d042e0fc825d04be042c6e4425f84ba4324015425d84be1cf412e44a58f9a571a12fd56709464b7212ec16b222a0974398841725c6094412f866d09461abc29d825d03f205ac67d84a517ca09e410e8626894b14ec0fc87c3059202f40c48237018a0fec717425f894619b43578aab15d2569a12ec66d0eda23c4071944b04a105ae397873b0c0a105c25285972a4e1d24117874703c6559c578816b047647cc277919a82d71cbc39d8605082e1294578863d0e9200240f18b310e8e165ca9388a5045e128c0d39097211a460c97e81a5267212a49fd815728d2097406c963f00ae0f445c5816b04bd09760f181a502ae0972578c00925c9181630287470e92559a302c6670b2e1abc251c6a109461cbc3a4822f15e2181436084a495e31e6c35184a30e5e2b5c34d86a101c62d42478c24d001e23c2251c4a30d421a6c59980e315e12d46004844696671a8c25187330f362b5a595c01100360c0a05dc0bb15210ebe58883af249d2c960cb814095e30cdc34d86a1001223de0078af081c708b407188f6962f08e4aac4af191e20942251c22f0d361a843cd86e70012128c398841711ee23c422344a3845e16e42514aed8e7e1ccc20b4a7f94fe2d5a574c19f0e9651aa573ccfb2a492b8e34f86a712012b760f1883f06f12b5e2a389d095ab17349bf4ad186720ada565c1e3233e06822a6c79b0a992b2638595029587195c56144a9822612a2561c14f2b652af6303860b0b56122255dc129095120960cb882495674f342c895cf0c2e21a2554d1f321ad2a9e2c987b30b012a9606d89de953723fc2c995cf15361602551c33522c50e2e007838a9543165c39d86070b5a160254fd42b0af6133c0a74499aa6a12645d04a9d8e8e) (ReplayFast.packedGroup 6 0x74605680090286066c08a8f7f0482074469382ca80af02b400481430336045402b810d02260c2403a877520f2349c4c082cb948e25e20face0d1fca3b5c7fe84631ebd06962f485e507e2260c4348302830b02b4004800f0b2211844ca9401120d055e03e83788287045404a8057022656140568009028618540ab830d032e238c0c1cb6b16ea2d6c58a8b7114aa1a34268950503be54e43b192bc82af0024089811503c606941d8809f0dc601c409b812902562a443d282cb175624b20a1c115012a015c0899585015a04340f18009001e100c0a1819723e602440e988fb0d1205440ab800913f1055e0e88a3b011e29ba0a1c095022656140f18439015a0024007859108c225cca0085e1120d025602b81132b0a02b408681e300124b8c578868913b21ebc1818b2b269a0254186819b032e0cc487c8a91028610e42f8816b03ea0c020a1c1e300ae043408980ad15e21a243d789d92b0a04545958009060602545488197033602f497195b30b9a238c332409595e202f49a681132b0a045404a853b0a72524454892f107f256cc68a409595e20dec54e84d50df9015e0568113022a078c004800f038607140c28183123a055c0a18057012a247c3ab8abd1565055e0ab811303c600240078a0111ba2432500c1c302b605640c18185015a04540f181431ee2025461782c71ff523760048159030602b408a8095098a3dc46178cef07df09044bc41f5993a043408981e30012003c3d781d313b207d446e84450ad211a469283ef140129ae04085f1148e29ac5e28bca95d3078c004800f159607c404891f317752aee55d89c886370c6c013444586fe32742224a9f91063de253fc56914fd21be32b8a9e826704cc88341f1824e04ea0dbc1f1036d008e011886e907b004c41e46fd80262ba2302c5ab0c09042e0b5810a82db00fc0b6464f8c9e56e2372c59b0dc9194e32986fc837707140dd405b8396016a00fc01d003d103e4f2858080cf103c033437ba12e0dea09ec6e902792ed6b148c7a944f220c63e486f803621ba313c5930c4d0276020809c837706e4513405b8376016a5d4c835118a21a253fc5770cda3282358c6b1110629fc6ef4b7f8c92292a526ca5f05aa29325a9c5252b192d460f595ba966715bc4fb8bae966305bc0d38026964b069c7404b178b3247a49188140873b0e749674ae9804201c44c04ad78ee62b5c31645cd89461732488c29112212b5614b82911cfd2aa614d82991cb92a7604881e306052a567978a45201928ee3568a3a848f367c1238da4951f46dc3649402938f271c5474a91878a37ba547cbd517720b5460349c79752271a545c8e326f2103253fc2831ba128ee5df8f94902355d44084a2b94d62be45e54a1d8ca62a9a50cc8831d9d1a9e3538b9d1ae600b46ea437d8f360df420b4a0d96d63e545ba868d1629255e218843304b2150203dc957005201ec400499d8b722672500c5e1189927fe004943880f701ec0e9478387aa1e0a4f8d1b91f7927362709396915b026402347938d4618ba3c7c7930f1e2d52047c08f29351396b1b91e28317114445680ed1e39060611791a100e206040c584a7005227fc11b80e888e311c4272499998421ab21f4c3e91e2d12ee25d888e922339fc739829705023aea411c013190d1e963d281eb0282050c89581270d2637ba3d2c24121f604ac3d28ad30012266c5298b6315f22bea002c6d905760b744118829102a1efc00293f091bf163414c86d926821d6227ac4af1ade13d49a7805313b1236e37883d70eca16ac2d481e4911b16ac4cc48038b5606423a3c747099e2e822bdc7490bb22a422b6c57b0ada184a328c129291d1926043802686b7572c1ad825915150f1e2c8819086b7159412c80090e9a08bc3a385cf0c9219444e642598e9a09641178c1f2465096621385350c1618343038403001204243a6822f0e8e176412c83c50b9e0b040a0835b097e095c4e4435b97163e3212cc74d0bb2182c30687410e6a096440184db0c0e1d3411787410e6a1e1430685810cb6182c40186d30912186c29d842700121d1c285871704a208e44368a4706b629bc28194ac84b31d34305822f0e821cd449141098cae096408483c70e9a1d1c1c4c009058104263a087350f0a0f1c12c85910e9a1d1c28585f11f96042430d85dd07120024324916f0bb2109c4468b8118d6544c18390831f5d22360f091108213002412c8fcb0e821cd43c283c70e9a08bc3a386490c0e04245c543c78b9e09621c4c5910a76549a12cc7170e8e1d341e387410e6a1e142c881910da64d6412c8e771fa23eccac9917a84b31d0439a87850b2206441e3874d045e142c12c837d0c1614ec446861b06b70d6c01342598e821cd43c2859103220964434864f2a4d09669ac87410e6a1e142c88191078e1d343a3850b18da0e6c1c48c6b0bb209621e3c7410e6a0f141e3859112210f1e1e3864f078a1d1c3a68c6d26b21644a9384210012176426d94c911be581a1e3c3c526b21d0439a87850b221d34117888d10d2236c3618fcb0bc224fc1e341758b7205d24f7c6ad29f63a7a4eac7110e1a16da4e7c74b027d2706a6491ac93330f54a5a480f901e35c241dc83b11062f4a0c6c183031a074a01ec03d007652aa4c1c56f0ace06424bccaf314962be458f494790d224463c2819091e34eb444748efabc6)))) (q (q (ReplayFast.packedGroup 6 0x85c6fd452f815a173c004916918661764128816b001e0f142c993610a5e1dec30d88ff0bba193c11c866d1942100c8ba808d2c7e14f47638d8d029a57ac7d3453d94c6271c0e0894c8a5f02b42e78c330e76274228dc25909fd144e2c89527156513fe214887681c337d40708f9a8993015c8d0449d8d7e19e2232c5670aee178478b445d86ba406222ccb2d1e1e2dea203c6210f2a4b1a1edc4af2bee4d3a1e1cc93176a14f21d1c3d305a50c6e3868711068d02e69f080b884e7465c1394313881a10c4368430f845e304a0dac009036a0c3c19b83310cae4bba187c79b0e6e16b418983c1002229ec3cd87370b5a0c4c1e0911d0e9a06d4187814086271e6c4b2430f878221a4224864f276610c20dac2d3036a0b663c193cb2c0d0b4e2d583c6836b1e6c1cd96068363136423541ad94fe50da0b0c0ed00ae046a068d12f2399024e5c0809317120344013805703c6131c0b08b55080e20c41868895110a06b45ca919b0a722e3c0128754835b0344013809317122e04263816116aa101c0f180570a420c4c5a180751726423c3aa416181262e245c080d1004e131c0b0833306520cdc58f8b43062e2e520b0c09317122e040688027098e002452e8ad317261adc9cd889511222214444816116e206b429b8b8f036214ec5ca41b188ba131c29081b4835b2b4c5c980571702024c5c4879d09aa2d0c0ad81ad171d05860048a5d00ae2e0420192e30aa6466a068cb81001229740498b8902d203445b886df02c206c45ca85531ce20f0c4e58b8f061a25bc5a140d181a22e540d8c00914ba075c5c080931712148c263854f112644b40b081eb21662c7ca9b8443168505860498b89098e05a45aa840702c239ea068c40301a20b4c5c940d1a4be2274420922f16aa225c30c8893117e44b444a887f110a1e2c0498b891702131c297800914ba075cae58ad3166a0c340d886bb02021a342b591670bf24a9424e86fb0366021442483c901a10b4e0498b89170214bc0048a5d03ae1adc165c685221505c60b88eb68127024c5c082cb004e148c187831b16aa23941698b9309a6423c16c8e89166a2c7cab18b4285a7572c26d9621166a0b4c58f431b825607ac18d8dcd17250c6e04990b3163e148c0048a5d03be176c449912d2a6e0e945a1430f8a46024c35a86cf0d862cd45c985db09a62254464908f16aa42cc58f82d50d16146a049cb95012614845c0409397022e541658027061e024c5c984d30635024e16585b516aa024c927431b89b23a5444e8841245e44ac5aa430f8596009c3c5800914ba077c24f8b6309a21554448889d105621049178b5506362c7c0d8830f15a62cd45c986b90d0a437218dc78b03be155444988bf225a225443f83210ad61bf4080868d099203fc39688370df21bec43e84650b0e13fa187d0cf04a6098498f8b42836325fc4bd8b1f0c520c9c5a1416196aa0c6c58f908301260c341d1816129d22cd416b85cf1725058618781c502ca05845c7916f233e13746a18b9317020b5c0d88b35074224121d1c02707462d5418794e9292a317c59a82d717261e4c2f1834687472d543cc8b63038a05945c78513277a239444a8891110a22243e98b89170213440d891a7004a0e841ed8b352ac61dec1d1845916f11f4ea578b3505ae2e4c351c79b0d4625922a9cb950a8a324c0ef850b0f16154c44988bf0fa62e4c5698fd300ea0c3458f8b430dfe22023e9c05703be142c3c58553112e18643e98b1f0666282404092d30156090458347d389a6015c0f38a890eab42dc59a46fd86420f0a36fc64916e11b1e5bf8b148d133bf476f901e8ccb100c30a88e28ca33b3c50c94a88c6b2fc422845e986d20942228c4510c6a25cc22886350bd21d3422981c5240e072c0de92f10316094497195b312ae253c453418b8b32578c22a845308a223bc05f9535072a003c22981bd174a2bc445389031266062a2f4c00f11fe15a45f4866304b239222dbc22f0f3e1d5c3a9870502f616643aa44d580ae4a5a1f8c8d1254e08ca1e1c78b12724b521d8c6f10eca2b942d485a715d90dee47f886886f30024007881b135233ac2b785b6837300240dc81c312a6467a1a8c009013d0c0602b8f388597015c16542d180ae2b2a165c12b2329091e02b896283eb13140e8c057028106962b783c2830b173c349405580aa34720c1c18f07b1055e36f8246822b00844dc41138c7a1f4a086c0a7036644fc11f40c1951e0b4202bc11500ae173c0609095021a4b8c36381e317f22e2a086c05703c62fe40608ea3022a2cac08985cf001204340078b8b15763f2a086c0570b9e04540f18bf90182043484a80ad001209040ab8e8d04e22e2c3568fcb011e3e8c4bc4157822a1ab40f18bf91656044c181800900e2055c0cd818317162f9a0c1c82f12f1055e0f18b9f06a2259a060c13700ae0f5406091e5098a171c2e780ad022a055c97186ad0306045435680090595060e0cd81970306304421c4183878a2a2c506415780ae04dc1ea80c1028702b437b40c18012003c060885e820f29cca6440959362383a02bc14303360454086935f012a044cac280ad03c600240c280570a7a07440ab8cef020e230403a96371306194456e41579a52060a02bc1e3022a044c04a8143021a4d7c0cd81852b0a03f421981a503a2055c0fa805719dd055e086811302ad) (ReplayFast.packedGroup 6 0x169c2ba86f1130615c43668057034e027c890802f0eca16a43e186f119d648b457381e4813f1d942d385750de2260c2b886cd0f86164c75b80bf018627b4088965080a300bc3b286f119d600bc3b286f1100a12ac2d38575130615c436687c30b26027c05683e101760ffc890854f00a2024cb218446817702ec38485070a023c9c0e28163233e1e846a140bb84f60e5c3ad903f1b6240741e481be813f00bc3b285a70f86027c01781ec813f176405d40518de200bc25587650b4e15d44c185710d9a0e5c471402f898a164c1eb83d5005e0024007809f0716014497880d71226071c89385450a7e1cc439e84f307e61e14553858113ce18c4226866d014221ec101952d02aa138c4888978838f0f5402892f1001221ec04f81c70de21ab42c98333133232a435641c787aa002402892f125c621ea06bc3d500a24bc404f8009001e1bc42c983c31e2e5934229866b038a2bc44f940518012027c1c5802f07aa0f5c1e286f10b2601441e1911b22261d2c06b810b0332071c1438e6922ba250c2b540d7813e0144004838b005e0f5c050911280a3027c378859300a24e1427980d70a7d0146004809f0de2014406b80a103e1096e8ae805e83e31bc41eb8009013e0e2c056805101ae1d2c5d3873d0b76003c01785931a5207c44f3840f048202320f8c09f00120e2c01783d7221e0f541e286f1253209ec243915d040636ac32488511c71035e3a5853907f244e41fa929880a30f5c00480ad06e2180c04f838b005e0f541e286f10b261ab42a286a928aa2e8c32d913d22420ff488780e100c6450406b8051045a27943d380e786660fd206bd0632082039c02787ac80a345041b880511c3240347b19019009e5204073923c80a3450420a85871bd638cc71285d701ce0144243409f805e00242c986f101ae4e140f8861507ae2a2c04f83d507ae21ec05092f104b5027e1eb802f01ae164c0f88a8b0012185437883d508160284039897d013e1ab4020964484b7102c039897d123107c62d980d70012003c37883a681af002412d800f01ae16fc1eb802f11c637242d980a1067207c41ad425b801200bc1eb83b1001e164c0b585bb11c623ac12d80a08763002443d800907ae00bc0b588e307aa4bc4205912100e6180c471800f0ba2028437181cb17750e9e5d1835a850b10ec142856b0762410477e83a71e8115ae00b901e89df13bc77e8d750b0e45749d744ef9dbe329c0968ad4850b3ecc7df8ecd074e3c8a017c3d5078a0a14277856b0afa161c2d2802f071e213c3e085c915aa3b7a2e4cd751dde50b472a45a58afa15ac27782850de20f541e28593155642241a6c5871dbe0d322bec56b050a0f541eb83c50de2164c8068d9b1dc6013c2c493c31d0a2aac00b456b89de0a140b583d7078a407c7fe89151df913be14286f102d60f5c1e28593025a13bc80f8f9b0afa3bf2277c2850de20f541eb8593025a0f1400b83b18b0e27a41a6cd751dde3acc76088b70b4a0aecaf08844802f366c7718f2f1f0a00c415d827f002e2a52142c3d7078a278a0f8c6f1253107b61cb802a81ff439410040f3892e23e2041c093010601d44fa879514ae2e1459f86ff03be0904580862303a2572c597834d098a136c67f8b7d11221af44504083804e020c56981eb0f4609045c290b3146216e40b480ff160203cc26284dd14562d7426e800f059e572c1e081ed25820ec40c280d483db1374ae583b102763224092827081ff44740f840f3801e0b3c58081690b9e03cc58c80ff001e0b3cae581ed0e661a6c350874b277e1e142c0878107d20a149d98cfd1446275a142c4350bca1aba0f6cc6d1176194207fc0a106aa14fc3ad8e3681e7003c04980f316d607b452b40f38e121e1429a855101fe24f434d86a101e613ba07fcc6d0dea599c1be8f448107024c3d181eb15a60904580828503b614a43118ad3061a25a44b68a57167e02ac8af91e728b22ecc4a485f31122224c0418085163244d489680ff07e10a1631195cb0f121c5c0b482e102961bfc1a188d303b62cbc52b8b7d01560a122a9c51d1ee50b3e35185cf059d029e053928e8a9f1c24551453d875a14be1f3961489cb015c8ca42bd857a1eda267c0571265128e1d68450891b123474c447390b23cba223ca5516964c145b443a38e2e27ba1adc65914390c4e2ca83d310050ac618980ad05620d6c331805715d10d6e189800f0a3a0dec0e842b1862602b4251879b0a7614e43a6935906b6015c03a8965048e0a849d08cfb088e198c22a827908da0ac45358e6515d50c4e02b81d113ea173429c853b098a128c3cd8ac9062627ac56884db2b962baa189c4c509462b441358d22859f1e6c26d82e7279617244b2866b0d4226744808f8f223a050210bc1eb120d05ae056814d042e00242e785bb059e2e8400789e702d6181c05042cf842e02b40a685bb0012003c3a382cf0012003c44f89e70bc20c4a167c0ad042e002400785bb0b9e05342c98ba107ae279c30391e90281085e0a680ad042e0b3c1d185b919d50e8e1e3869d15350b3e437822e829b02b42c9814d042e139437386ed140d085e05684ab0e9208bc267414d8b9e4a6405685cf001245a461985d904a214bc1d183d702d657cc37295e3045a1cec00785bb0b261604ad98aa708e61e4433683950c3645d4167808d0a7a3d5c78f8ec7029a)) (q (ReplayFast.packedGroup 6 0x5047518009001e19ac93e8347225601fe50885d0803300bc0a0801900fa00bc06c816b07223cbc6f28eb30fa23d0200cc07d0012003c0178593028245bc06c805700560e4400c89832a521d9c56c816b213249f425c896b0c4e1e948c888e3087242f49ff8518803301f4017814101b20e4402b8ea322de002400785932b96426400c84570b4e243c05e816b23662b6c0464019805e0504ae5909905ce49f437386ed00fa0364015839100ae45bc004800f0b2605ac2dc807f0a8e194c56d8019080610cc21c8f8d0bd627dc7f180c3048202ec2a5908880330b9c93e805701b20024007808d003227dc599911313e6145460684a104b9023602b80d9011a25745e0408d80ae1e94155834280ff16e40b586ed01b2164c3ba86af218a345203ec009001e00bc2c980bf00ae173c04683d3215201148b78ea3155601fc8d0816b0b7646dc04f927d012a1ab4087852d00fa10d45d7854081d700c47b2846e8187030c6c88dad1b0e205c6d340c3a14e096c3dd87bd0f561fc40fd8ef706c63bba04ac0bd0129027e0178ea30012003c2c98ad9022a44ac2bb809f0a59025693e954d012902f697891f508a5025632993e7086a1cf44ee862680ff02f42c985cf017e0234555802f22de42a41e9805702d601fc0618921012a0aac3c340c38012003c2c9866b267224941f6837880ff05ac05680bd0b26173c05f808d155600bc751916f008a42a41e98009001e45ac9c7841b00fe22ac2e8875d01de025205ec5930b9e02fc0468aab005e3a8c02280572256138c0b5927d055602565c58000811b025405f802f011a173c895927d22de16ec120816b00ae00240078593234247d45d7911300ae0f1405e84370ae61d6c12e40bd80ae45ac2ec8540812b02fc017808d0b9e44ac8b785bb02d6015c0048593012a02f420180a10d5a32a45c5849a817b44ac751927d00ae0f14004800f0d5a03ac13d8117229602f42a08545004620f205ecb8b1de5025605f802f011a173c87e909922de002400785930b762b6c895927d1d4605ac0f580572166463c3cf88eb22d6141404a866709c6288c21c80131416238474340958b9e02348599292811b02fc04680c30d3e015c004800f005e02b44928ea3012a46842e84095811a02fc15480c3005e45bc6998009001e164c2dd8ea30d3e24940b580ad00ae025443d85d101c646944008a031ea24ffa04ac0c3005e023434f816b017e045c08781110b9e0f1404a802f1d46002400789250b7605ac056859310f6174405e91a5005233440998f510ae5023608880c30b9e02fc02b83c50012003c017859326c204b40b58aab2532464425f813f011a2e2c04a413f80ae1c1c6e3412d805e45ba088c02f22de002405f80570556030c39f87330f0a0444007887b067608e410e8aa68223173c2c9812d017e0aac06bc0570f0d016e35c805a818702fc02b966b0b2602fc2e780d7005e45bc02b80c301d7142c35493850cd2141498340d7855250ea061c5cf19da02fc2e780c302d60f1406b80bf00ae0f142a284031c25035e6cb8f292012214476d40c3805e45bc05680570012164c06186a918be2b1c18880d70c364a2a06bc5930d521e9c3d940c38d5633bc3348306817f00bc0a040bb8d36038c2a4409f8ec221ea02dc625119a319a028c5891a6100067cb8f6b20be41a47fc80011df100be04f8593005e002400780ad0c0a014405d866d078a016c46d816b08060a1205dc3e91249014602880bb0b261bc4a2a827b013e0f1402d88db015a18140b5802f08062704344834d0ad5014602890b30177014405686f10b261ab43cf824114510146028809f00b6236c004800f005e100c3788593078a278c0d689c880a3014404f83c500b6236c056860502d60024007802f0de2164c201827b1382015cad384ef23e6067c096856a80a300240568051012628cc262887b0462186ca9c4051815a0024028825102d600bc02d88db00a247d421986f1282e2e8c859929880a302ec02d88db02d600bc05f8433139e05ac017805b11b602fc219813f017605ac017805b11b602fc21980710de21cf4028909313a101460b5802f013e016c46d80bf0866002405d853b00e21cf400785930b7623acafd850b0de219ec13d869f13ce038c10e84170d6a0904621805120f902fe05d809f0b7602b4302802f0de2164c8d293e70cda199c29a86ad00fa0dcc8c083270f4e15fa05dc05b11b602b4302816b005e179c21c409f8eca16a402d80ad0c0a2b0201ec03d1ca1016e335805b0de24a4c2c99385015a0024007802f013e02ec27b80bf2a4a14d4b0f892521e225ac4c795670a3e0ab205fc0f901de120419c82ac8177164c37893850cd605ac0568009001e00bc05d94a72a4a12c400a80eb086610e40a7873d13ee249205dc16b015a00bc378853508720f5c06c896b1661027e33586f1252609ec02d8593270a1c5c056860502d60024007802f080608f404f85ed00fa10048c091f5124a43c429a854f065e25bcb19822d093e0aa459880810ee2270405d84ef08e502eea5694cd0bfe116417289c4813f164c378938502d60024017809f2a4a14d4916870924ae10bcabb8434813f02b4302823d0b261bc49c2816b001200bc00a80eb156e10bc29d848080a328fc79a402f801200bc37880510eca169c2d48aed19d50146028802f0eca) (q (ReplayFast.packedGroup 6 0x4fc48d822d05c2366c3ac804d0fde1fd43fd8815115e345c105820d201a16742af8f8505a61a5ca8983d500a9001e7718007203e3ecc01d8fe50002195c810858d053201ac02883c7078a3cbc9938d9a80a3001c80f803b1fca195c028806b8b52169c4f0920880a3001c80f8fb31dc600048108d9b0eb21fd441387f70f7e00c436982990b1a164432b820f00a2406c63685cf1d4a0dbc16e900d1e5e0d6415d804d1f0a33dc0fc80c9118621ec2e88063a1c255c2028c007203e3ecc771800120421d643fa88af00621b4c14c858d0b22195c42d86f30dd61c5c45283dd0ff2198480c95131f0900ee01d87171dc600048108fb305220c34107805100c62c8415785030cbe1172031c03b00020c34003901f1f663b8c148822f00a2154c02cc6570e2e40847d98ee3001209643a0873509fe366c018875907ba1fd432d865f115e0dec80c855b145a02f2028c007203e195c01d86d300a24074004851a80a33b8c00090210b1a001c80f8fb30cae24bc3fb87c70fde21e4686809300a2404443291091c321a9c201940c80a345cc44d82e90c4606fa01dc0012042001c80f8fb3061a00ec70c86570c2a4824216901d0e4601445cb83c70db20024160901a80a34084391865710b6406c9d58b84807700ec77180012042204c3fb87c70fde42c401b8007203e18540498403281a4edc80e84212022457c310806a8077001c32b901e800f366c01d80510bae3b8c2c4803100b238640ff87ef0fee21e43df8219000e018c0488fe518de50a2048cee300a200c42c481ff0fde21e48b990110bae0864003803b00b238640008fb31dc60a44018858903fe1fcc45487f5106640843909155064a100c0b48441019233da034c00924750166771803100a2162463a403b80a2175c77185891d0a00ec6cd8fb3052e08043f787f70fea1fcc43c87d70f7e209c4549363043208548b98007001a02bc034805913be040c0eb888b019e1f243e587cf226a21ac45c80910bfa17ec295841881234ccc11a82bf05b90146771858905c201440008091013a40649bd82b91dc64084742888f0fea209c7d9829905ba0ae477190211d0a223c3f787fb1f661b646cd80ad1e5e024c9688a450b4202dc304409d9dc640844658e84812300048108ee31f660a6402882e10bae16240f78d0d01da0244960937b04f20a941b8865b1fca0ba439085c30a061fbc3f988a9034e5772048c051033e3864020800120423b8c7d9829905c2175c2f8809d280609bc8528073033202442058b14813b40847718fb30532170c3f988a90fea209c45782b9008207e42f882a51fca4554201809d03324074205960d00e6406413180c2813b3ecc810819d013a406a0cecee3053205f636c82dc80a300047718f8502fa3a1401d8589051608043fa88af033e38641718fe505da0b842eb8d0d2042198484d901d033a01447d941ad8806264a028c2b3067601441a1417d9dc605f40188d9a82fb067c70c82e31fca065c1708ee302fa0d0419d871704f60aac7d990210cc2314428f86d9203505f60cf8e1905c63f947718197004e010407e82ed0bae16246868fb304fe08043f787f5216222bc00090210cc2014428f901b03921b6480e817d0d2a482c3ed8475202222242a2951108064e5a028c58904021fbc0f78717066a01446288941034f0d5c0df419f833e0004810419f834e3e140cf8e851dc600dc04082e10bae16242f88d0d1f660a6410091530fde1fd43f990b1115e22a49f4901d035e3f9417487212bba188c0df87f9035a40620dfc6d50dae42d20d7c0ed054a09dc96086712465069e77180370b120a3410087ef102a3ecc0d390190e063cba0d3cee3051a340c7f2819f1d0a00dc2c482010fe622a49f4901d0336009c3fb87c705d602042f881a702f2075c4068403222613cc29f41a7806e162414682010fe622a48a986610102175c2f887e1116a069c38b81af0bfa100c9b89112835f188c85541a78b1208043fa88af00a24ccc348419f9dc616242eb803700ca067c44787f311524fa480e87ef216202042f881a71f0a06b69c387d92022444c4e641a79dc6223c3f782a301fa19ec12981a7056625020d3c2071e5d067e77188cb203105de10d8d43017e05fa0b5d20d10e2479a04bc097039a36220b1c3cd1f950426a968d050212164432b93db067d053e5028597093104fe97391c682670bd485c412d801e2b8c467857a81df03bc0e0903d1f2e417c8358f3d0506205a08ac009001e004400d801d1d4614b2088c657280103660048176818749f423582ae817b3a642469021091e3a1205dc3d525e1028676182831e19027e54b8dd2812b16ac1d68190811b17dc2928c4680ff1c24b1e407d9cd201cca9640238f2a188c32581af2a7100661e58fbe800300bc0a0807d00021bb4004800f0b72008c00c85470d5e0c6c99c93cb22010066011807d0032000402b8009001e4ecc383807f19c9008e2c9807d003200042dc816b00ae036400482e724fa0284958870700e6008c217941f26bd01fe01785311b8d000603e8593015a015c00c80092342003c0178983032212e4255896b0ece16a42d59099257e49f44cd8000803301f4017814101b200ac2c9807d003216ac01781910282015c751916f0012003c04693cb269a284c88e81eb00fe0d92046c02f0b26006403e85ab0322) (ReplayFast.packedGroup 6 0x10c5929487296e0b1c041906f172216d40474083828e2c62021c27b029a194200bc5cf2b0a010c022809d027651ac0a084db114e005400880bf0012003c2ca934d005e4e041598c890106005cae288551e55020e379802f09b61314004800f10d2285c0a38083176e20d428e8386802f02740049585008a02fc0a0802f05664e0426d919f114e010c00787750b4e005c2a68435014a194c12094871649005e2d3877527021bac0178595083a0dec4d48016817f173c349814109ba0274004800f0276467c05f81a123e6591a05fc8a7216e04ec093809d0282136c235919f03da072405f86d304d607320e4c0f1017e050426d846b09ba131404e8009001e1d6c983879b0392476420e837d1ee609f422989d3061a09040a38a2f17f907b628293230cea1a620e6ce9b20de3bec830858d09750726ae090b723b102762e782230a16131437581c90eea1bbc30d809c8393136c8f288a72b0a00449bf841b1b6e0054056802f001209ac37984db098a003cae5883510c20acc12741c79336137c7e541c5944a26f445140f381e629ba0e0c00708f21244249906526a229ba0dfd03b08fe410a0d7c04d22ba0f5479e41a7870200040a2419fa33a0f34407419d843615fa0ccc53f043e15120c8c5910b721bac31f408b8ffa022a0c2c7970f1e2d5a09fc007014603e40998595008a1d5c689839f0ac60f4c8f2862d148e28e471a8ef9209e019c8344133819e08bc022859927ea0024000813306c247a4af7860b0c0e47941e989250b760c3c2db805715b245bc7518ca300aa0a74128907d214a04540bb823e826723f40678599045e01149c491e50cae25cca00805722de499410b804880e301c4081c0092561033e7d48d9507a63fbc02783c500023ffc9948ed6807703e400383d70076001c05180f90266040c0678725135636c42c48725078a182479f40cf8b9e36540998103019e1c5c1e286ad04f626ac42889ac819f033c41c8ffe82671c5c47e80090b3208bc02293890cae25cca008ea3042e1742081c717045e3ff4067859b0206173c354411b8492020a081c0cf0b3641b438b85710cd6015c983916f204900ee07c80a3000e4fd401d810300020f4c7f787212085040e1e9904080774fd41e2803b1b66040c00090708207013c77e858d072500ee9fa8103000200ea081c04f00020f1408187210b0a0e4c76b41039dfe16241c940f98d26001a077c0570a3d033e4dd85d2817b16540c840a38032001a048c0092175016638390ea806f01140b040198b2a479402c827b05560a940c780191e7a3f2c6d7906b1f2e3be43ac82bb0fde1fec522870f207900668f280910e9e00646c88d7f1b0e369c6ba8d59057600dc52288572751006605190a700323b347598ec119d2001200cc58d04021fdc3df80191d4a3cda00cc58d04021fd441387f70f7e00647528d0f1f1500662c68019264d028e36c8f231b22006468f8ecc812316547e88db51e863e7477f90a70576024436983132086267c75240919a1e20a43df9609078a4fc202cd1e500b200240078057099e16541868045030a56141fb83131d4645bc1e285bb124246dc271902501222ab40e09067145e2b32048cf231f963f247e68f7708e23efa02cc057099e479402281852b0a0fdc08d831322d63a8c49091b709c603bc7918fcb1f9236447e88f770f723efa028c8ed0ca100ee6d98d671b29005e42a8678800f001c7b181f71dc6000481080170da63ecc14c80ad00761644a008cc100b204fc48d82390e160df201dd01f1dc63ecc0038f630002408414c858d007601442b086610cbe3e1480c85c30fe622a4048872102663f92048c0710c02100c85c84c305ea028c15b4051800240847718fb30532005c3698503000e3d8c84f8fb3002e3b8c00090210b1a1c847f287e91e5e21a480d8d9b11be191405e80c9287100ee0568093203e00048108ee31f660a6400b86d3000e3d8c6868e190d4e436c3f7881500761c8438e87190bee3f947978051147a0244808918105c20bd47c282bb2bf102462c681ef06ea116c1ab85a32169014600090211dc63ecc14c90db0fde42c40038f631a1a198432e8f85216a0bd4310918118f2404201dd01f000240847718fb30532386486d87f5115e1a9c00b86d30b1a31443fc85610cb6198480c92251f0a03e4048846c802f00ec000902100a215bc2d580171f6502de19182728123444c27988e280a302b40288567016e08b46cd8f2f009a15a401d901f1dc60004810858d1f66024414c875920361fbc3fa86d90ff622bc41382dd1a1e082c15c8f850abe237c34880bd0e4223b47f240b78076407c0009021000e3d8c7718d0d23ea505c8088433222638642ea8377276a1c6457e8b730c4606fc7d940919b363b8c00090211f661d643f988a90fde42c43fd84c5000e3d8c028856723ba15a401d901f1e5e01342e38017111a02441168243041608242ae85a105720aec7c281bb03a602dc70c81e3090251448d0817f04e902de473809d883e024a048c0071ec647d411394172022006c64b8e18802f3cbc6cd8ee30eb21fcc45487ef0ff6407c0038f63201a005c11e8d17045a47d4a7b941720223f9450185d522a901467718d9b000240840c883c51e5e01349948fb280773b8c00090210b1a001c7b185e30cae16447d988190c260a6438b82591e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x350a1a6c00f0db90d1e00786168687003c2a8433f801e1222198c00f1e390c960078d4886470024538412f801e04ba18ac00917050c4e00788068623003c8144307801e2faa176c00f199d0bae00784be85d3003c49342e580121202171c00912a50b7e0048fb085bb003c8f942db801e2b6a163c00f175d0b0600489c4857f002421e42b980124eca156c00f170d0aa600786ca853b003c60f4297801250a2146c00f11850a2e00489fc850f003c4e940b3801202ca142c00f068d09fe007892884fb003cb00426f801233ea131c00f0d81097600492ee84a7003c47f4251801e23aa04dc0090135031e00480c6849f002447a424d801229b2124c00914c909160048a668053003c01442438012298211ec009149508be0048a508457002452f42278012293a111c00f0b01086e0048a4884330024529421580122a0a107c00914d108360048a5a8417002452c420780122902007c009001d03fe07f8e2884073b241518fbc83f302b404941f79fc20a347bd41f19c8a49720eec7ed0662042c3ab41d99d663cfc7a184911e09068e2b685128303015c8cd410583ba495206dc009099103260208180817b0bd486982f5034500aeab6847f092e3a5a006cefb1c2e1ed2001c00d00060e04015400d9c02000471d80031bb2163c14c800d0192356467b804d1bc900360068d58816f122c925400d800637642c783810d4e000471d829904021fd441388af0fee2134089947f1c4a38d405b82dd001a379415d8c951be902de0018dd90b1e0e0435380011c760a6410087f7109a51fc71a81131c4a0f5405b87ef0ff61b4c16b82d3017a000ca3f8e351bb2044c7128381020a432c7198403223e11f447140b781b6000c6ec858f07021a9c0008e3b05320dbc36c8e351ab2044c71283d51bb2000471d82990006163c1c086a704021fd441382db0572044c7128de5057637d41b786d3106658dc1698e39016e383447681f081b7000471d80031bb2163c1c086a705320d641b786d91c6a08043fa882705b60ae4369800f1066036c6ac81131c4a0f5444682d30b563794b1b8e39057637d405b8e0d0bd223b44108dcb008e262424b8aa4816f0c3439080b681b7036c71a800303b2122c0008e3a83b3000c71a8dd91ab20f343f18de482270f244d240db81b6076436980031bb2163c6ac8e01005e223437586f31c76379407282990eb21fd44578827001a343c3c18df5022643820ecc22d01b6356412080031bb2380401783d51c7658dc6f28759009a1fbc3fd8209057207640f8cdcb092e10fa0ecc00307024d44485843e81b738940018dd90b1e00bc7008e3b1ab2379414c83c9264d02f66e58de5015a38ec001838125a229142ce8e2507aa0f1cb1b8e3926a238cc485876f249617dc5c0400d9c76000c1c08e331216502a001cdd9017a38d40f88dcb000238ec2478e1900061b4c1898d59049a235a001c0db1c7207c46e580011c76376444787f70fae320405e8e35091e4e0c06f8df5000605a400687f5115e1fbc85884771c6638642ad87170e3e38dc3478e2b0fb2138467895e481b707c46e580bd1c6a000471d8dd9111e11dc71987f70fae3204247938301be37d433b80db001a000c3fa8827115e1fbc858858d1c3241fc2f886570b32380436c836f05ba156c34a81d90f1a0ae438b831f0ac209d42ac8d211c9638ac1f1840314ed07c60008e3b014638347008295017a38d436c803b1c3203e40998e390b0a01146ec892f0a061fcc2b088a922aa100caf840bd805e376471d8e19017a38cc8f28dcb1aa6320466f40bd9c3238ec8f2938107ae56146e58c811ab2004400a888f269e1fbc3fa8e250f561fec45781f708d61f6433b849f096212cc0fc80bd1bca16742d392d107520ae40f88279092a43cc71b8535291607ee32c87a683f338648f283d71c76372c44787ef2b0a005464087f5115e07dc23584b10cee1f646ac8011269e389402788270b2a163436986f31c0233dc16e82df01920ae41ac827921e6038c47b41f787ae5614008934f1c4a47946e5858d1bea010c3308e39213638dc3478e2b0baa06dc6f241f1878a03e46e58e3b1c32561400a888f20fe1fdc3eb82a30b1a1fd445784831c6607c4235918d1bea15c499e86d3017907c61e280f91b9638ec70c9585002a223c3f7907f0fee1f5c151858d090638cc8588643093e12c40f881f71bea037c9ab41f7878a03e46e5888f0fde386483f87f70fae0a8c2c684831c664e042018e391ab25614008934f1c4a013c3df90b1098a1f640fb8e2b083638dc47883ab0ac2379412284071a7d07de2708e3908065794006935683e34e0420185950cae010c3ff841d0fb219dc715864d09c223fc13b9397056e37ac4f0940083db16541eb839d215e21a400981ec839307246f041ed930608a20e4cddd025208ac2728c571a5e377409a899a834300242bd40bf80ae13ea052cc9d0085020e9b9824726e61b845654043814a4dcc0418b170c16002402180bf062a0ac44794043810600040a08b170c1600241598043098a0fba05fc001056602940218083162e182c004800f0c0e10749ac93730be221ec22a80bf0472122403585b902de2c8455c8ab5155e2ac40a3c62129b902fe00080a505664d649b98b31233e1e1a052c3d70281020e32b86150856109c2cc940117d220b42ac80010566) (ReplayFast.packedGroup 6 0x32429a865717d24634210814d039e45bc18d8508839f053406485350cae2fa48c6920908420f1c0cbd16f0b8e0b1a0a6c0c90a6a03d408b865717d246342108137029a137c1b883d50bbe0c920a6c0c90a6a195c42d4147820a0324210923f0a6a195c5f4853705660adc13c834106d242da082c0c9084214d432b9209002a00742c882ec81eb00140b7865700420f541fa40d386d60be2041c46b1449010e32b873b0e861e6c1c44021800a010c0a3937d00421d0c39b80d3078a020c13580370272041c2d685af2ae6073a041c0210086051c064840301a60f149be8083041e06d4169408381a60f14010814701ea1cdc3a18005128e17c432b80d3078a010c0a380370106024c186828704820412069c0d3162605340108043028e1d0c32b8197088609041ba4197800a010c0d88021028e0c341d7414d8042010c0a3830d000a0da40d883ae81a7010c0a3937d004209ac09f8005006e03b407a874d0e6e1d0c38b80c90806181c1cb80570a3e10c435380030ef6195c4f48eff1df63acc2c58491272221143fd85eb04a608b432d8d1701a63bbc36983d505a503d6010860d019100862c88657028e010c5f4824506d60da4a5986110bc24e54a9a8021143652940cb80f503a609041f740218cae051c0218be9048a0dac1b495350042214c13a80f5027500860a38043048a0da4010801d029a03c2122c147272a0d14122842b084e0b42122c043028e4df40028657272a18442f08345032e20b4a7c830d098a001c3ec802b1e01065e01b8197193d051e06481470b22195c5f4800100860014a9a8611105a500456f816f0cae0e247c086c51bae03620b7c65708c200120a3c4030002010c12c860d02f6051c382870b04e609b413b41478002291c02180050cae17c47b9875316421e7c1c4824505a6083cb049373010605bc0498ab5028e2aba107c007295a492c26181be840f42dc4e4414d8482031a082c105040e092453c820e820b04145884043829a010c175800505b20b4a175c6570086032405280070ca20914201800514de52b4925849105d609642304245800a131432b85f1012609142608bbc85d736c481f8403014a3bec00383c91dbd010e0a68043078a001432b800707aa194417586150806270476f8ec11aea3acc2748eee85d7001432883d50086001c1e286570e2e173c1c4874d03b2038c20180c881c7194400389c11dbe415c7608cd91dfe124415d88bc80870f5c002c0e30002032420182eb078a0df4002801900850df617580010192100c0718141078a04cc002436581c60cee000865085d70bac16980e3019202942018001072200163288007235a3b7c7608ef91dfe35d40028eb285d7038c052800105d61e8c1cd85910b720d9411185e1067631b449f839085d7164400085b905d60d9632b80012cce0324636837d17d10cee00080e30ca22c4a175c2230192195cb338c6d06fa5004751839e81433f2c54f80a0833f220c0cf8a9e81af45bc06b426d802a008448b40e381c609b413a85770ae2032417583c706862062175c0c901c609b413a82712b1615dc2b481a905d6195c0a085cf17d209644ac8161072a0dfc5568b8b1f950b2612c8958853b43840a1426d81da05020e1c9bf137a3962071d0fd01c503d632b94012412070c164884b06d6281a072c65717d21e7c37440e381c6032432b86f7028245bc919812909ca15942e380c10d920394510884a81cb0cec1a2826d0e161834303829d0e8618ec11140e38002032432b80e30b7231b42c88343051a044407a80e50ef2072c1cf40f58cae038c06485b906862fa407a40e381c6195cb1b80f5a94a0502071c0e30bc616441f040e38cae58dc1b287a506ca032432b86f72c16183412c80f501c605ec6eb43658cae23ca1a3c657037a03148c786f6834746d4ae340c9a72a032432b81a30cc64f341dd859107ae44241a3837b06c90eee9ca865713264b8c37b839d0b22229c874439d80ae264a0d1c657034603269ca85910cae184c2f09527279a032420b800100060e743cd839b0b9e404c1dd82b10722270a1cec0c90cae184c2f0841715860d961ce840d0da1032632b899325c61bdc546826f000205040cb80c906ca01041b08980882f4e540008381027e05020a7c657029d0fd61fa841711a906ce0d9928e8717195c34d872f07160682079c0f3000d06fe0df83c92395106e8f280f9249652b220cc02b000d07761a780ab0fcd05de226957c82db13cc40e857728a63f744ec403da45605b401e400980120772064c009019104b6004812c801f003c0bb4417801e1192207c0090945085e0078216859f003c16742b180120ac218dc00f0635102e004845086f7003c1bd4407801e279a1ffc0090bd10fde0078ba887eb002431a43f3801e14b20c5c00903150df6007837c87df002440843ed801229321f4c00921e90f8e007882280f7003c03d43cb801e27521e1c0090d8d0ec600489788757003c41a43a980121f321d3c00f10e50e7e00485d0873b0024214433d801e0cf2110c00f0441042e004810a872f003c51b438b801e2a821c3c00f0a990de600486a486ab00241aa4377801e3caa1bac00913f50d7e007835e82e3003c0b84267801e099a1b9c00f13450dc6007892486df003c491415d801e05721a9c00906a50d96004877c86c7003c389435b801e)) (q (ReplayFast.packedGroup 6 0x11c3a1879b003a181c00c82e90cae008437b8029026a096413d84032c6e0b4c1578257232e263c4b884fd25b201ac4ec839080ab011c3a1801d0192181c00c860d05d2195c01086f700520ada023c6570192008437b86070c1a006417480470c760f1c26d836e808f008400e80c90cae1bdc306860700320ba4014813504b209ec20183c50b9e011c02a806b800e46b482b8edf136610fa02ac381027d011e00c84d9028100a639d872f0c76101a010d0b3003b0064064801d0c0e008402383b70cae015437b863d00520cfa02ac019003a01543a485d880ab032400c801d0042181c014860d008e0edc12883b90f3e0d3400284af04b21124666844f25c6088c25b82e905921d4c33c836901e2074c0b3801300de3f02023c0c90032007430682590042195c97881a10dee1e7c023830f068e589a023c0190192007401086070c1a0ba400289e10c72136c0648019078e00a600e86070c1a0ba412c8021000a195c26b83ad2b7e000437b840f0a7a0b241c492e3016a27841b480c5143e0ddc07b8a42803b008432b816f075a0fd200cc019003a03d200fc4a525a5006600e865717d2011c00e801f029e00a432b84dd07120c9c19980550a3e006202ac1eb029a229c9b58698803300a4023801d003e053c32b84dd07120ccc00c801d00fe032432b8bf112ad007e023801d0cae1644014940117e2032400f842b072a085a00fc047003a195c014881917e203241ec81a500aa079c00f830280ab01fc064895702060502023c07f08ce000400e8657008e216c26f4047808e32740a0404780aa266c00e827b00fe032420180bf0a824c1c02340558052007403f86571fa6046c2a084448053195c01486f6808f0dfc0a340298cae164400e9401077e08c200fc0990231007632b8055003e04140528055003a195c01480bb0ded00a600e80c90c1a181c18980550192007400f8749014a038c12c802925c6147c21883eb12b204e403f8047089a03a40b389d8808f007c3a180e50cde0074064801f0e92096402a80a501c600a41e28403008e2f4c41d8edf0145011e3288b188053015400f8749014a007407180c90c1a096403f88a700d600a41b4895926d604ec42a8a1f024a049c19883071002109402340298192015400f801d0c1a0294453817100d6587412c874909ba038c1e284c50e6e1d0c18686070806195c37b863d142a0ab4374895f087e00a43bf4105866a0cbc12e40e38cae0f440c540c58cae1134227840a803b032412c801f0e92195c02a801d018a1bdc4ac81cb037a038c052873700fe04ec26f8d6f06f6572c960849c805300a474f8e77050639ac730838d1abd00a60148f9d050227c4792838d1b2500a6147829b13e2360c1c68f18803b01fc0648259003e1d2432b8055020a18f437b89590052004c971801502ce00740528db7083a10940aa402980aa041431c801d0782007c32b80c90c7a0ffc3a4860d28f200a4484865506610076064865700aa041431e8259003e1d2437b89590c1a1dec071807f003a04c4138846906610416052801f0e6e1d0c064860d128d038e00f87370e860154064860d0c0e195c19a832f0dee18f4978886d17320d32052c01f00aa0014035c335065e195c12e401f80aa032412c8657068e02940358005025a0d840718141003e20041f5835a81c7015406483470cae02940358005025a09641b082d308ad029606483470c1a09641c58f0306c25812035c4df0cae00041c44055800201ac06482590c0e18340108175014a0f842ec827b00fe100c07181411ade0f1409f80551dbe10fc76640e3814a01fc0e38141087e35bc349837e814b195c1c484de80d7008419c83350cae01ac2e781e101262e2c2f8864711722264a71406b8192008432b83350c0e01ac39b8743067217c41b7833f098a186c0f0920303f101fe08280c90cae029403f80e301ea04445f8865724122fa4a7287690eea0f2c1c482b5032d044608280a500fe0324071865724122fa4502827d29c9038e38480e3000a008402183e7244e1d4c666815f27c1038e3848657000205ec1b08f73043e0e2400086570dee45bc40d841d131a0d8411f896f123501fe08280a500fe195c5f4837117e2177ca72407f8e920294064865700fe001401083d507ce102a03fc0a50192181c1b887490b9e0f14082840304f60cd4132807f07a60f545ef91ad000e415c242843e80ff195c19a86f70192181c03f832f045202941b885bb0e921c2408280e305660a5c0888a15062a064400c83d883230f5c43a89d882231c242828acf2159038e08280e2814b041406486570002164408888f300d61b4c13f9257039e216c37586f306f615fc32d81910dee21b48708021014a038e1528677233e1412052c27b0e2e100c15980a5036a04fc07181d8836b09ec20182b3014a0a5c4e08a6f295a1a9c1ee41918192041432b811111e6073c42d86070002090419a8191036a14ba0e7c0c9020a164432b811100d609fc479834317d22fc4a7241118b22000408286571c92073c56985b9051a09fc78181110bc24aa41cf41cf8b22000406484030cae0b4c4c186110bb21bdc978802104f60adc34989c10392137c1c84147860a3c22082c0c90a6a195c5f48147020a464c2358001029b0acc07a4147829a032429a865717d246340e7814f028e03d20e7c141029b) (q (ReplayFast.packedGroup 6 0x98a081c01d07560d0207ad19d144e3af206dc32f001103661578eb9001102d602e89448137220c0fb409180de229c50f407f82363b4c07a8fe080df0acc644800880db02a4020c0570e0e371c02b851f0082024404d807300de0aac036828b00fe07ac3d7899308060ae413d818f17162a4476e407f803226842e28c6d2cce17bc131406f8082015c04d807300da147c14582b915a607ac2ec87af06da030c3b480b506224c1c5c5906680bb01bc3d1805d064e002419583290b6a572c0f5801701b2147c07381b9000201fc17280db04ea463461b854112bd036e0048c550cee071206cc2e507c60d8c145809101360c2c705958b150101be02e832700de0ca417290ea80df01740378327015309ac004406f80ba0c9c19586ac80bb01bc0ac805d0ed20c2406d806f0482056402e87690612505c7bf80a917460332037c10b020601c403780d90611042e00080cc81b31da4b1740cd85420adc00440a98f3e0cac38580190ea202a408587ec8153264c00080d8814f020405340878002599a042d1e7112622fc89688911056077c3ca8e750e5647348a1931f010a037ca409345101101ae2fb85f3029a1e543f5886700d64b5c94780a9190901aea2493e480132c640438af3047a0024035830d220a0332035c08715e6033400481f9047a479c44e884100d6009c1ac867d0222052459041118da6015c0f1820680131434290806b004e2c8c0048b1c810f01ac0fc823d15f2134c2688b2116260c04013406b80d6148c0fc81db22c2455a035c06b164207e43ca814f02222b4c186823d010e2c52088cb1100d62c84291816902222c440358b2103b607e42919157113a21040aa824d024203a20aacb1103b607e429191570af222720a7caf3029e0904588806b1642076c0fc852322ae2274420816902aa0446088910482ab2c44917824c829f01ac59081db03f2148c8ab889111120064074879b003a0004045839b029e0cac58e8b1b23862c3a0a7c06b164203a418681db03f2148c8ab889d10824854588414d8c3e4cd2097c5230cfe311c99a861d21bd01ae0a684d302d22c3400c812f04822c446d09233145e0c34035414d829a134c120812e829b134c58882d705e50526074807519de32fc0c04009801248b2045c0010c550196468804d00ca00b404540cd84822c4205cc8c7019902b623580b9015a0aca062c8c50ea102fe5428997000d02ce0808e8e813f0e0404f81d5082257b47684099886e23849ff867316d5010e02b963880134b8c0008009053a006402180990a723e0ca2083f907f653d4031409980120a74021913724f20b4405f807304de44e41a890c70165010e29d82d10132010a004d45f00124602059c1f50132031400c80730292142c0599275032603a414487510f3e081c5b64149818a00643ab830d066e32246a0404380e6010a028c60f00a209aa0a3c22d028502b62cd9430802f02b400b413b815a1992099c0ad07fd04c605681e8825f02b41d8412d815a2bc2093c0ad219904960569636823726f45548f1082230c3408d40e387aa16ac08840c78a162b84071815b09a9010e021809a80ef01dc063411b81d20c7208cc0f902810446ab8823e820b07440f040f7a15210d404e8db881eb0a8c73b40f1882a000a049c1c117e9022e74885330156052c0a483f0810f149c04381b314e901560008386803b007426e84c505620064074830d1a82009c0ed80e9061a00043cd824b0656024c58783870f2a052c2859213078618ac58e8b19288e0b3c58d401d89ba131400c80e9061a00043cd8335065e03c407a808b070e015428586c3013a34bc07b862b003a34f207bca2f0b6103d6074861b05620cd40f085cb2a72024a078c4c501d20cd41868f0081d3000400c862e81cf092c08d406b8ef601aa02acaed00a90396320818481c7143c3af40d985922bba064c4d92255031600c8824817f00642de40098032002205dc27b06c902d61338544814b00648d9407f8faa3222035c76b15ad018e056839e80ab278419e4047861a0882021c05706bd008616e8188803b0e0c00340198cae008400e801908c100a607c81bf0835006600e84d90031007600c812b0042007400c80c90cae010c02383b502820d6c02a8029085615646454029803a010c0a08019008e0ed41ad80210cae2fa41d9802900c60b8c0f586f70b8e1d82031c0210192195c60880210086006402383b500aa00740a0835b0192108464540558cae171ca0040478042010c32b801920a22e8425e8be90052007406485c7280218442f083d903060e540a082172332152c09940438032256c16980210032195c36180010dea164463494010c22036403185168053008400e865700520cb40ac81870b2e2f62014c01d0cae00a437b83330192010c21695668087195c00e802901ce1bda014c021003a006401481350cae2fa400091968053006432b8135005200845f4801d032a066c0218237286a2a4a021c0c90052109c210819b085a006427288ad025d00a606480210052195ca008599123500a601083bf04620072010c6570086006406480210e16181c306801d026a0ba437b80290e6e2312021c01d0192181c00c860d05d2195c01086f70052011c3a18055008645fc8e89513055d0156023879b0192181c00c860d05d20154169928280ab032430680552c12) (ReplayFast.packedGroup 6 0x2c412789b4808b07ac09490b721fa139407e84c5004e01e474a81db01a100860a1808500420c9c00480670f4607ac2da95cb0b9e07e410d80451606005c57a8afb0996048c35e84ad074200041b1894d01aa186c434813c810b050c569806780ce2c2203ec01920c5008657b807d004216d4ae58b0315ea07e40228b0b1276086c04280271fa60c040048afb09960c5c58040858dfe1e2c35e812306961b6c3ee852924be17d40428891098e0524450859f0959008657b802100fb4b8c85985d9004e002418681f902961e540598b0080cf019c010c021161501ee199800880cf019c859800880d73f2c0128e7680cf019c096802680cf17641d2830d1602531457b402184362c240a1806703f207d43ef806b00ae02d43c585f715fa2bdc57a881f00120cccab382470a16029c010406b80ae4daa033c0270286019c0048b090a52077c0fc893b23ce05344488893105622fc0358af709e22bd435c82cb160101ae294878b0dfe0c644e591430db64c7c39487271cb5019e03381f916121f7457b81df0a520c840f887630f522bec06486f929e217d4343932f04f6006402e8afd127624dc5828b0300d613340b58a8915fe2bd41f3936b1fe2415407b843280e34dac034c02521f9019e04681f880a73f4c004404780122f9c01280cc808b077c10d403b8d0a04ba00ac01507ae0f4c2ca83810b76173c0298141008a000408a803b014604fc06780d9094e011c0648241171601ea029c01507ae074200ac693002a050201cc1c31f95005601786930b2a033403780152c2600e4029800904622d440a14053805e1a4c135403985ea07b200ac01510d2006427b80390c6e4e04224809d086900e6017869307021b4c01c801d001213dc173809d05a202b403c81cc802b1bac3798693005e01bc2ca877506c642bc00a923310c100e60aa8a46806f0e441c083c5023100a60148291052a3bb41e68d7a805336541e68ed705323fb2012c02500ae44740148009006e136c9a64037824a00049a6813500a1009601c80450012009401b800101a900de0128029006e04947b894a4806f00e402280092b96426408340258072011400a8057006e00a400484c503f2014c261802704322d740eb806709b6572c5af827525822ca43ca855529c215dc338889516922214569802505ee034c5b089d90476049c226923e80cf2d74201800900ce3dc45944053a36e01142018b5d1652019c00c805280cf2d94000868b05aa006a029c057004e08640eb8b5d03f2011407784c509b62d7c3ca855529c222544498b49110a44b43d1802507be2d8459d808b186e0594052837913b100e60048161067500de0148057006e1514077800306aa270c1cc80070032002407e80010ca2291c0838c950e8a2afc77380bd05323dbc2319070806f015c077802900060d5488e89c3073200240008651020e32548c4934d0126136c2b48094805300a401b805710c600640778009007203b40d8805300ce238c0008a470e8a01a403887e51bfd01c6639817713b101a618684c510a60e9416f800280cf015c01380390362014c2938029006e006426e80ef00124ff404785451e0e0952029c02900ae009c26e84d9027203f402981310a8a269c754883726462dba01cc029006e0f14077803880a70afc5b5918f074a04c4291830d19362cf201cc01900ae009c0048003000e42243288355224e148c47189e91df500de00490a9006e1942014c3d701de100c1e28019000e069c0018039071e213c3e089e907aa096c6ba401b916629f2007c0c700ee0f1407c80290706049400080d9148e030c0048135232e014c09d835d00ce006c007814280cf36541e68ff880a70f1409280c70052000407c8383018604d45238009232e045c09589830032015c09c8053003632ac4ed8fff0f0604da029c1c1148e002406c80ed094e057438a81d300064cb41b9805280530f1407c80c700ee019c2018bad295a0004014934d026a0542033cb6b0032015c06380770002291c0048067003655846944067878a0d6c03e843f0aca3dc409a83c10721006e02b80c700ee006c014806900060d5400d806900061a9c1e28983024a291c07c801907062d2c01393ff01860c7c0b98cab07fa014c62d94c10bfe11ec30e933480a7291c00483c501f20064029825707b61934a5694c914de53340338da9022640da029cbf5247e14fa014c01b078a260c0928a47001203e40638019028a036402b80770806030c6558135232e01c40a780290272014c1de82ff02ca100421785410e2e05447738385096a03fc831847f20e1054621f88d8829f530409d8bac80e30d740388ab68277055c1e681aa8187291c00480f91336137c06184ec826f03e46798cca818f509c0854077878a07ac1b682410bb21e943b5876d02b6057c02b8041026e043c08b84df02ce1a4c03b407b83f2090c57c8b0a80ef12bc00c81eb00f6031c0cc816908661ebc0a88076818f053c09d80c716d600bc5fa4169803215040cc84f9086501ee1dc807a82cf0f143d2815f09be04dc0f5836d0ed609040f2802f026a260c06c8935131d057e1e28b5082b700242ec86ad148d05660ef822a82ab028c135414f803210e20a4d1431296272c340880a82431accae3410182020e8a027c8c123ea58c2025c7ad0096013c256411b866a0022088c19d043a)))) (q (q (ReplayFast.packedGroup 6 0x8e116800b01b22a64018800504f6368c3f787fb10f2008c1e4800329023d6c78a8f4d00b30134015c2bb0411008e00580d91532001413d8da30fde1fec43c802b2902342a006c00b005e03641e2801302860dac002832700ba016c1d08021098a005407e81f90c46003402c846300450166009802f0016036454c8002801b002c06c8a99061a1314018800504f6368c3fb87c700560f3c0068059243e217202ecc052ab208942b3894680b7002c01780d90026008454c801501fa016c00184631ecd016e00580d915320c34018800504f6368c3f787fb005601647898f591ec21ddc7a54037800a09ec76f80068057001413d8da30fde20542c4800b1c4637c46f480371bc619842eb81b700550166018800504f6368c3fb87c7001a0d3c3f988a90fde1fec43c858926c64d9c86c80ff2a2a1bfc0a5862321561e2406588b1216a44d44158235263a0b0c2d192d0807f1b64687403d8006001c1e684631ed500de2c48e231bd2387c38f80fe8057388c6f18dfd1be2385438184f51c35004e005800100dd00461f2947f1cd900160048013004a00140158041002a0042015c009001642240048013004a001400a802b00230004008402b804a002c4ff80d68027002c380401180161ac404d819f0fa203d2006c0ab015e0222005c0150016000400680130199002e0068001056e03b40088241006e045c02b81e1007a00e401f8059001609a482c8370801709ec000800d0022090401b82b700ae00f408b8039007e00640a281fd0fea22bc3f781f903de09cc9bd802b0cb619c48bf843f0582055c1c9800b17160d5c4a6405984f62d940e48b4916522d746c88fcb00b603ac2458f20807f00340074039a2de090400080e918da021c11880390752460400c937b1d7e026201ec0110482003400082b700ae0784507803713b206ec118861b098a54e40fc402b801a09cc9bd865b084631ac3da802a807309a402f8284806f0044120800d00020adc0768261141e48ccae5811700ae04a43b9877b12ea0ea44c09181006e45bc00c80990a1218b42a04037822e04e44ec883f191e0fcc1ea8982805b349c04b4011801a00440a180350f4900ae7dd88e91f79004600684c50021004e0048013007e00940028145008e07fc3fb802b05220a7c6c88f251a321822015c84d0f7e3654a3f83cd27e23cb200dd18f0c5a565a009cc611cfa3fb2008c1f902860084569803500ee2be410c400d801a006c0088241002623b400f8124802700341528068802300341528161002600ac02c8b9d0986000400d802501fa00440a1829d045a002405d8145166e07fc0fc8d9100d631ac3f7802d0f621fec68b8f2080570a9417a8b4d045100460158135001a0a940b08011004a0a74273402b803600341528025024a500c17a81431d464984919401b801a0a9401280ed0002173c63695cb035226bc1b5879b00360d140cd837f16b9006e00680ed054a00940008c6d2b9626bc1b592c105ea06a42dc85cf00360a744db401b801a0a9401281610022173c9a68036801b050401781410032006c01580070f6a27a4249840313220032015c007003600ac02e803900da09ec19981ad249500e685c8418805702a413d801b000e00ac92580f3192a1062015c14308062644202807319c213ac118401b805618cc4de80191cee01fc15182031c0e105400d85570071006e20a84a900363254451402b8282006401580071dbe3c1403288e2805700f40a282010fee21340338007005602044718e9f007a01c4153867707b628d2040c02b000e019c47180711dea520c33b83db1b8500ae0038067007a051410087f7109a020447c8c9500561f149254081810203c44c28ef514de325401540818102444ca66847d04bd020677a907080e3257c5b540678872100c01e814504021fdc4268007130a10cc9c3802a80cb444c9c380be80bf08746df404f83f20b0451795b716ad012e120801e808b09040104043845e474c4214035803e050a016c843169e2a1c5bb401f803e07ac06485cf21660e940388b8b005a0004048402d8012009496080010141007e2e781f9006a0b8406483c50042010c00f84c503a2009c29482150c4602ac8af82c528b2479c2f9802d112244d411a8233009a38b4a58805e803f0b840108623078a011405581df2b8e007c09081a3209222442eb8e2d005a44d440488870469011602e80c9008a210c0258327065200240128101004d012e421820b048e013c0138e710419011611580c904161adc010834f03a243f47e5802707da076c0048931064e013c106404381922e345cb845f048500d6010862301920f141a78795006a2d1c5c68987172e262c12186b7099a02ac0ef85c1003e04840d18891042200b4450804b05de047c3db403580421e5431180c9069e00d45a08227168a13342e081df0d6e224482488a10e3656c201ac021008a032401a802700ae13948cf80650a16344416e804280cb2e2c3ca862300ca077c0ac884300ce1a145f180b880cb139408e87950c4624ac06e8891113a44d45f180670156007c09082c503ba02040f9821300ca054c16889610a6e25da033c323045500d637f879503b614a418c814b16a600d40a080fd0d0500d60a583190a52076c1a784c51d2a484c4488893113a20ac896931f24b605e407e80df006a522c08e87b703ba) (q (ReplayFast.packedGroup 6 0x7440138001000a005404580210019001e0028025005e09aa002c019002a00140a38001028a050401f804d000e00242e385bb0006003c00880d90c5a48cc21f80612a2601c49bd4011801e00640028141002a00040a280090006001c07e81d1061a016406d91b7087e07e401380e50582148c882868302962ce2007c019000a050400a8001028a002400185bb0b8e001c02681d122de051c0fd800f00b20d048db82db00b60bf421f805d0552285c030400f800a07448b780110092020402d806b06e100260038005020a07440a08147002a260c0fc80271a4e00b40e48029001e10fc18680590a46004a003c005028201340008147003200542e78c6d00120c3400e80550f36021c2858a1700c2001a004d5cb028200fc0e88001002a002406c401d802a074401380690019004e0368043220a2c9a006cb4924822d9a003c353220a2d3a002c147002a131400283c507aa003401e8013000e06bc68b80330a2100160a3802f002a07e4262803703c2009c018801d024a260c01c80050052538ca9c88910ec6186c039803b001e01bc03e403b90560d24262830d01b628bc5938b3905e2052c04282bc805300a40334037802a131402b84e50216223418680671a5d00c601780150032051426281e1006200e40028037001e042a01bc02703c207e41868341006e0b040279539145e1d8c30f8b5712a225545ac8b5300762d3a01bc065236d00c60a3802f002a572c26d8031006e020c02e807f00cd00de01384c5061a040c021861b006d00e626281c91b1100de0fc84c5129900c626d84c51a5e2ec403a91d6805304d4166934d00fe01949074021808e00a46c881630081000e1e28d91006e010401880032821002601080390011007e116801e806b08b401a402584f60092023c27b008d023e08880208007000c04f408d818a0022045c27b0e71022613d80c0810f1a8c0044085821a0082041c3f7001102061d3800880ff21b401040618006018203ed197001101ce0108231001101c682c802080df05fc004406d80060a4a035cc5f001101a600194c080cf000ca56406584c2002202fc23f0041017611c802080b708740104059854a0022026c10f001101060018ec8807f045c004403d80063aca01bc0031da500c60018eaa8057000c786402380063c2a009c0031ddd00460018ed6801b000c6ba400b8006020c0374005812e07e2001c0050002000c00580d907d201ba002c015080600140008012800b0004001800b01b22a640374003803200545ce80031b22001413d800b0002051410087ef0fea1fec4138011004635f46c28da5001a0f5401f8d9e804700441e280150006001413d910f1dbd00460088015173a001413d8001028a08043fb884d0fde2054001910f001601bc00a8b9d0006364407c8d7f1b6a361c0098703054e36b427a8db08027000c002827b000e36d405b8dae802300545ce800504f600040a282010fde1fec0018d91001635fc6d387771b0d00360018d91001635f46c287771b31000e00c80010056100c009839d0062001413d8015028a08043fb884d001a00ac008800d002a000c018800504f6051410087f5104e002c01b400d802a00ac2018003002600c4002827b00160034011800101b2051454c82010fde444c1f288e32a5a205423e803d1e0a11fc03e40238026005401580030062001413d800b000203640a28a9904021fbc3fd80232a5a121c82084e91f35003600980150056100c0018031000a09ec005800101b2051454c820102121fbc40a800d22260f9424388e308fa3e6c381807c801b00c4002827b002a004c001802b0002051410087ef102a1fec00580d9153204242018023001a03ec6418d8b0812104c1e487032072211c0b690448057000c018800504f6002c00a802b0002051410087f70fea213441380372912000c62d40379f763e1c799902d206a0aec0be402b802a00ac0058013000600bc0a28031000a09ec10087ef0fee213401b403d9f0e40d47998703204d00de40a802f1f9e3d0400390711f361c0c153906309ea41b2015c015000600c4002827b001600bc0a282010fde1fdc3fd884d00465334a4440239f763e1c80787771e6500366f38e211bf238142748e2680070004006840300060054018800504f6368c3fb884d0026002c06c83e900220054003400d801a005401b400d80060054009800d0002008c1168031000a09ec6d187ef0ff6002c00383cd1f963cf402c8f968047002c06c83c5000a03f40a1813300820dac193803d06ce0bea006c0150722000e0068013001600bc06c8a99002a001c3e88002801b00342018013001600bc06c8a99002a00c4002827b1b461fbc3fd83c50212008c2d5888d2226121c471844b009a066c015822d04120aec070402b828604cc19a81d309f2150a011c3c5001a004c005802f01b22a6400a80f903f20f2420a83830bee2b146208df2801b005401b800b005e036400980150062001413d8da30fee2134006822d0482008c11b802b111a06340f080072496016c0178f43054e11fc79f84f51e75016e0fc84c50b1200c402685830b4254e2015c00d045a0f1400980150062001413d8da30fde1fec07c83c9000a09ec0058f3722ba27040158f8a80470f1400681f900260904005802f01b2131400a90e1004616ac44680e32ae2063430d81e12a71) (ReplayFast.packedGroup 3 0x1140028009003e086469384d101cd00260018005008a07e4311928b003e00240f58d368013000c00c80010012014c03c4005800600640008009000a01140fc8623004600ac00382430e3e107a003c00700050026001811b0f3e006c577808c800b000c262804503f2188c004800d003e0864a9c800500ed003600181f900a6009c0ed95388013000c2628007808a2be40fc400580f6076c0134003803200140a38007002a00040a281411d4600242e385cf00062cdc0948b9b0112016c031400983f200240038105002a01a40e4802c8013001c75181d10002051c00285c518da017c00480e90f36023c6734009800e))) (q (ReplayFast.packedGroup 2 0xc022801f00060014003800904561a1c262804503f208641028bf707da04d410540098006001401281eb0b6a005c00480e680174b8c01340078006012c00380018006000456940079a4e001a000c00b0002000c1b595cb000a1bd435f80508017000c1b480170b6a039c00280250013000400540058006) (q (ReplayFast.packedGroup 1 0xc0028007000208ac3438009008a07e410c967d17ee076c10592f3004d00260018045000e07e4004822b001a090c971802703b659f401a8218801b) (ReplayFast.packedGroup 0 0x3000e07e40228001045600d410c80052cfa090c0ed800a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34833 : (runProg 6 (evenMask 217) (s34833,get4 s34833 0) p34833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h76 h84 h86 h88 h104 h106 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34833 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z7722,(R u1 Z4 1)⟩,⟨(R Z889 u22 22),Z4578,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1923,Z5740,Z1923,Z1923⟩,⟨(R Z2778 u22 22),(R (R (R Z6975 u40 40) u92 92) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z247,Z3716,Z7845,Z247⟩,⟨Z1291,(R Z4861 u106 106),Z1291,Z1291⟩,⟨Z2145,Z6130,Z2145,Z2145⟩,⟨Z2971,Z7124,Z2971,Z2971⟩⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,⟨Z1491,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1491,Z1491⟩,⟨Z2342,(R (R Z6506 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3136 63),(R Z7278 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z702,(R (R Z4304 u22 22) u86 86),Z702,Z702⟩,⟨Z1712,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),Z7586,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R (R Z7753 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z1069,(R Z4656 u106 106),Z1069,Z1069⟩,⟨Z1958,Z5777,Z1958,Z1958⟩,⟨(R u63 Z2814 63),Z6999,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z297 u86 86),Z3769,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1307,(R (R Z5082 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2191,(R Z6176 u82 82),Z2191,Z2191⟩,⟨Z3002,Z7158,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z530 15),Z4148,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1519,(R (R Z5338 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u48 Z2360 48),Z6566,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3195,(R (R Z7333 u83 83) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z719,Z4388,Z719,Z719⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨(R u49 Z2607 49),(R Z6844 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3295 127),Z7623,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R (R Z7780 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4754,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1993,Z5860,Z1993,Z1993⟩,⟨Z2859,Z7027,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3848,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,Z5122,Z1355,Z1355⟩,⟨Z2240,Z6298,Z2240,Z2240⟩,⟨(R u127 Z3049 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R Z4259 u22 22) u86 86),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R Z1550 u86 86),(R (R Z5357 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6652 u40 40) u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3217,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z746 79),Z4448,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1815,Z5550,Z1815,Z1815⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6879 u68 68),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3359,(R Z7659 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3661,(R (R Z7819 u40 40) u104 104),(R (R Z167 u12 12) u20 20)⟩,⟨Z1262,(R (R Z4798 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2107,Z6064,Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R Z7055 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z5164,Z1447,Z1447⟩,⟨Z2295,Z6434,Z2295,Z2295⟩,⟨(R Z3095 u52 52),(R Z7249 u82 82),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4279 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),(R (R Z5377 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2518 49),(R (R Z6736 u68 68) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z7444,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4520,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1894,Z5650,Z1894,Z1894⟩,⟨(R u113 Z2732 113),(R Z6921 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3455,(R Z7687 u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z7728,(R u1 Z9 1)⟩,⟨(R Z938 u20 20),Z4612,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z5751,Z1931,Z1931⟩,⟨Z2790,Z6982,Z2790,Z2790⟩⟩,⟨⟨(R Z270 u22 22),Z3733,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1295,(R Z4888 u106 106),Z1295,Z1295⟩,⟨Z2149,Z6138,Z2149,Z2149⟩,⟨Z2979,Z7132,Z2979,Z2979⟩⟩,⟨⟨Z484,Z4028,Z484,Z484⟩,⟨Z1497,(R (R Z5325 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2347,Z6536,Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z7283 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z706,(R (R Z4310 u22 22) u86 86),Z706,Z706⟩,⟨Z1730,(R (R Z5405 u22 22) u86 86),Z1730,Z1730⟩,⟨(R u49 Z2548 49),(R Z6816 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),Z7596,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,Z7758,(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R Z4672 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1968,(R Z5797 u106 106),Z1968,Z1968⟩,⟨(R u63 Z2824 63),Z7008,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3813,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1324,(R (R Z5087 u22 22) u86 86),Z1324,Z1324⟩,⟨(R Z2211 u47 47),(R (R Z6188 u82 82) u92 92),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3012 u106 106),Z7169,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4162 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1529,(R (R Z5342 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u48 Z2364 48),Z6580,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3200,(R Z7349 u83 83),Z3200,Z3200⟩⟩,⟨⟨Z723,Z4400,Z723,Z723⟩,⟨Z1789,Z5518,Z1789,Z1789⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3317,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7793,Z88⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4784 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2015,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2015,Z2015⟩,⟨(R (R Z2883 u24 24) u40 40),Z7036,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3860,Z353,Z353⟩,⟨Z1383,Z5137,Z1383,Z1383⟩,⟨Z2245,(R (R Z6322 u40 40) u104 104),Z2245,Z2245⟩,⟨(R u127 Z3057 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4264 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5363 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6672,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3221,(R Z7394 u83 83),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z750 79),Z4468,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1822,(R Z5567 u106 106),Z1822,Z1822⟩,⟨(R u116 Z2690 116),Z6891,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3392,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3670,(R (R Z7825 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z1268,Z4818,Z1268,Z1268⟩,⟨(R Z2131 u106 106),Z6084,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z7096,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1456,(R Z5175 u106 106),Z1456,Z1456⟩,⟨Z2312,(R Z6452 u92 92),Z2312,Z2312⟩,⟨Z3100,(R Z7253 u82 82),Z3100,Z3100⟩⟩,⟨⟨Z671,(R (R (R Z4285 u22 22) u86 86) u106 106),Z671,Z671⟩,⟨(R u88 Z1646 88),(R (R Z5382 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2527 113),(R Z6744 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),(R (R Z7468 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4530,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1900,Z5671,Z1900,Z1900⟩,⟨(R u113 Z2743 113),Z6936,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3464,Z7693,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R (R Z7741 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z1037,Z4630,Z1037,Z1037⟩,⟨Z1941,Z5759,Z1941,Z1941⟩,⟨(R Z2801 u86 86),Z6990,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z282,Z3758,Z282,Z282⟩,⟨Z1299,(R (R Z5074 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2153,Z6148,Z2153,Z2153⟩,⟨Z2987,Z7141,Z2987,Z2987⟩⟩,⟨⟨Z491,(R (R Z4125 u22 22) u86 86),Z491,Z491⟩,⟨Z1503,(R (R Z5329 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u48 Z2351 48),(R (R Z6544 u40 40) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3164 127),(R Z7292 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,Z4320,Z711,Z711⟩,⟨Z1736,(R (R Z5411 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7605 u40 40) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,Z7764,(R u1 Z38 1)⟩,⟨Z1142,Z4688,Z1142,Z1142⟩,⟨(R Z1972 u104 104),Z5805,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2840 127),Z7015,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3826,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1337 u92 92),Z5105,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2218,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2218,Z2218⟩,⟨(R Z3016 u106 106),(R (R Z7179 u82 82) u83 83),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4172,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R (R Z5346 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2368,(R (R Z6604 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3209,(R Z7356 u83 83),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z731 15),Z4422,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1798,Z5532,Z1798,Z1798⟩,⟨(R u116 Z2678 116),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3324,(R Z7644 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R (R Z7799 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4788 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2024 u104 104),(R Z6028 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2889 88),(R Z7043 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3868,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5146,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u48 Z2253 48),Z6348,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3068,(R (R Z7234 u82 82) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4269 u22 22) u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5367 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6712,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3225,Z7417,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z754 79),Z4484,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1846,Z5599,Z1846,Z1846⟩,⟨(R u116 Z2694 116),(R Z6904 u82 82),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3399,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3684,(R (R Z7832 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1282,Z4832,Z1282,Z1282⟩,⟨Z2137,(R Z6104 u82 82),Z2137,Z2137⟩,⟨(R u113 Z2953 113),Z7106,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3980,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨(R Z2319 u47 47),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u116 Z3111 116),(R Z7264 u82 82),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z690,(R (R Z4290 u22 22) u86 86),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5387 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3252 127),Z7485,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4544,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1907,Z5708,Z1907,Z1907⟩,⟨Z2753,Z6961,Z2753,Z2753⟩,⟨Z3489,(R (R Z7705 u40 40) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R (R Z7748 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R Z1048 u22 22),Z4648,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1946 u40 40),(R Z5769 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2805 u86 86),(R (R Z6994 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z291,Z3762,Z291,Z291⟩,⟨Z1303,(R (R Z5078 u22 22) u86 86),Z1303,Z1303⟩,⟨Z2158,Z6162,Z2158,Z2158⟩,⟨Z2991,(R (R Z7153 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z502,Z4132,Z502,Z502⟩,⟨Z1510,(R (R (R Z5333 u22 22) u86 86) u106 106),Z1510,Z1510⟩,⟨Z2355,Z6552,Z2355,Z2355⟩,⟨Z3182,(R (R Z7320 u83 83) u92 92),Z3182,Z3182⟩⟩,⟨⟨Z715,Z4360,Z715,Z715⟩,⟨(R Z1760 u106 106),Z5418,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2573 113),(R Z6839 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7614 u40 40) u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7774,(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),Z4724,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1976 u104 104),(R Z5844 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7020 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3831,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5112,Z1341,Z1341⟩,⟨Z2235,(R Z6232 u82 82),Z2235,Z2235⟩,⟨(R u63 Z3025 63),(R (R Z7215 u82 82) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4254 u22 22) u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1545,(R (R Z5352 u22 22) u86 86),Z1545,Z1545⟩,⟨Z2384,(R (R Z6640 u40 40) u104 104),Z2384,Z2384⟩,⟨Z3213,(R Z7368 u83 83),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z742 79),Z4440,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,Z5539,Z1809,Z1809⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6870 u68 68),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3328,(R Z7648 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3649,Z7813,(R (R Z162 u12 12) u20 20)⟩,⟨Z1248,(R (R Z4793 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2029,(R Z6054 u92 92),Z2029,Z2029⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z7048 u82 82),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3876,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1407,Z5152,Z1407,Z1407⟩,⟨(R u76 Z2277 76),Z6408,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3087,(R Z7243 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4274 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,(R (R Z5372 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2510 49),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3229,(R Z7424 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z761 15),Z4496,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5633 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2717 49),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3420,(R Z7677 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3703,Z7838,(R u65 Z237 65)⟩,⟨Z1287,(R Z4852 u106 106),Z1287,Z1287⟩,⟨Z2141,(R Z6122 u92 92),Z2141,Z2141⟩,⟨Z2961,(R Z7112 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z3992,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,(R (R Z5316 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2330,(R Z6488 u92 92),Z2330,Z2330⟩,⟨(R u63 Z3125 63),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,(R (R Z4296 u22 22) u86 86),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5394 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3256 127),(R Z7573 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4558,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1918,(R Z5718 u106 106),Z1918,Z1918⟩,⟨Z2774,Z6969,Z2774,Z2774⟩,⟨Z3496,(R (R Z7713 u40 40) u104 104),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z7723,(R u1 Z5 1)⟩,⟨Z934,Z4580,Z934,Z934⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨(R Z2779 u22 22),(R Z6978 u92 92),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z249,Z3718,Z7848,Z249⟩,⟨Z1292,(R Z4883 u106 106),Z1292,Z1292⟩,⟨Z2146,Z6132,Z2146,Z2146⟩,⟨Z2976,Z7127,Z2976,Z2976⟩⟩,⟨⟨(R Z480 u12 12),Z4012,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1494,(R (R Z5321 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2343,Z6510,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z7279 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,(R (R Z4306 u22 22) u86 86),Z703,Z703⟩,⟨Z1723,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1723,Z1723⟩,⟨Z2541,(R (R Z6806 u68 68) u92 92),Z2541,Z2541⟩,⟨(R u127 Z3261 127),Z7587,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,Z7754,(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R Z4664 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1959,Z5788,Z1959,Z1959⟩,⟨(R u63 Z2815 63),Z7000,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z298 u86 86),Z3773,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1308,(R (R Z5083 u22 22) u86 86),Z1308,Z1308⟩,⟨Z2197,(R Z6182 u82 82),Z2197,Z2197⟩,⟨Z3004,Z7159,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z531 15),Z4150,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1522 u22 22),(R (R Z5339 u22 22) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u48 Z2361 48),Z6568,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3196,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z720,Z4392,Z720,Z720⟩,⟨Z1770,Z5510,Z1770,Z1770⟩,⟨(R u49 Z2609 49),(R Z6846 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3297 127),Z7626,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R (R Z7781 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4756,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5954 u68 68),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7029,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,Z5127,Z1356,Z1356⟩,⟨Z2241,(R Z6302 u92 92),Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R Z7222 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R Z4260 u22 22) u86 86),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R Z1551 u86 86),(R (R Z5360 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2399 u106 106),Z6658,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3218,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z747 79),Z4452,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,Z5558,Z1817,Z1817⟩,⟨(R u116 Z2687 116),(R Z6880 u68 68),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3372,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z194,Z3663,(R (R Z7821 u40 40) u104 104),Z194⟩,⟨Z1264,Z4813,Z1264,Z1264⟩,⟨Z2108,(R (R Z6074 u40 40) u104 104),Z2108,Z2108⟩,⟨(R u49 Z2927 49),(R Z7058 u83 83),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3882,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1452,(R Z5165 u106 106),Z1452,Z1452⟩,⟨Z2300,Z6442,Z2300,Z2300⟩,⟨(R Z3096 u52 52),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4280 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,(R (R Z5379 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2524 49),(R Z6738 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4524,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1896,Z5653,Z1896,Z1896⟩,⟨(R u113 Z2733 113),(R Z6922 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,Z7689,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3525,Z7729,(R u1 Z11 1)⟩,⟨(R Z940 u20 20),Z4620,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1932,(R Z5754 u106 106),Z1932,Z1932⟩,⟨Z2793,Z6984,Z2793,Z2793⟩⟩,⟨⟨(R Z272 u22 22),Z3735,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1296,Z4892,Z1296,Z1296⟩,⟨Z2150,(R (R Z6142 u40 40) u104 104),Z2150,Z2150⟩,⟨Z2981,Z7133,Z2981,Z2981⟩⟩,⟨⟨(R Z485 u12 12),Z4032,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1499,(R (R Z5326 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2348,Z6538,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z7285 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,(R (R Z4311 u22 22) u86 86),Z708,Z708⟩,⟨Z1733,(R (R Z5406 u22 22) u86 86),Z1733,Z1733⟩,⟨(R u49 Z2549 49),(R Z6817 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7598 u40 40) u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7759,Z35⟩,⟨Z1075,Z4676,Z1075,Z1075⟩,⟨Z1969,(R Z5799 u106 106),Z1969,Z1969⟩,⟨(R u63 Z2826 63),(R (R Z7009 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3816,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1333,Z5102,Z1333,Z1333⟩,⟨(R Z2212 u47 47),(R Z6192 u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3013,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3013,Z3013⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4164 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1530,(R (R Z5343 u22 22) u86 86),Z1530,Z1530⟩,⟨Z2365,Z6584,Z2365,Z2365⟩,⟨Z3201,(R Z7351 u83 83),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),Z4404,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1791,Z5522,Z1791,Z1791⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6858 u68 68),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3318,(R Z7637 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,Z7796,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4785 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2016,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2016,Z2016⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z7040 u82 82),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z364,Z3861,Z364,Z364⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5141 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u48 Z2247 48),Z6326,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3061 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4266 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5364 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6674,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3222,Z7413,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z751 79),Z4470,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1827,(R Z5569 u106 106),Z1827,Z1827⟩,⟨(R u116 (R u84 Z2691 84) 116),(R (R Z6894 u40 40) u104 104),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3393,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3672,(R (R Z7826 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1271,(R Z4819 u106 106),Z1271,Z1271⟩,⟨(R Z2133 u106 106),Z6094,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),Z7097,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3911 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,(R Z5176 u106 106),Z1464,Z1464⟩,⟨(R Z2316 u47 47),(R Z6454 u92 92),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u116 Z3105 116),(R Z7255 u82 82),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z680,(R (R (R Z4286 u22 22) u86 86) u106 106),Z680,Z680⟩,⟨(R u88 Z1647 88),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2528 113),(R Z6746 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),(R (R Z7469 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4532,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1901,(R Z5688 u106 106),Z1901,Z1901⟩,⟨(R u113 Z2744 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,Z7695,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,Z7744,(R u65 Z20 65)⟩,⟨Z1038,Z4632,Z1038,Z1038⟩,⟨Z1942,Z5760,Z1942,Z1942⟩,⟨(R Z2802 u86 86),Z6991,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z284,Z3759,Z284,Z284⟩,⟨Z1300,(R (R Z5075 u22 22) u86 86),Z1300,Z1300⟩,⟨Z2154,Z6150,Z2154,Z2154⟩,⟨Z2988,Z7144,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4126 u22 22) u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1504,(R (R Z5330 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u48 Z2352 48),Z6546,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3165 127),(R Z7297 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,Z4340,Z712,Z712⟩,⟨Z1737,(R (R Z5415 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6828 u68 68) u92 92),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨(R u63 Z3271 63),Z7607,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,Z7765,(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),Z4692,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1973 u104 104),Z5810,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z7016 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5106,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2219,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2219,Z2219⟩,⟨(R Z3017 u106 106),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4180,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1538,(R (R Z5347 u22 22) u86 86),Z1538,Z1538⟩,⟨Z2373,(R (R Z6630 u40 40) u104 104),Z2373,Z2373⟩,⟨Z3210,(R Z7360 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z732 15),Z4424,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1799,Z5533,Z1799,Z1799⟩,⟨(R u116 Z2679 116),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3325,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R (R Z7801 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1235,(R (R Z4789 u22 22) u86 86),Z1235,Z1235⟩,⟨(R Z2025 u104 104),Z6030,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7044 u82 82),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3873,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1395,Z5147,Z1395,Z1395⟩,⟨(R u48 Z2254 48),(R Z6402 u92 92),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3071,(R (R Z7236 u82 82) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4270 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5368 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6713 u68 68),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3226,Z7418,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z757 79),(R Z4488 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u116 Z1847 116),(R Z5601 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2700,(R (R Z6905 u82 82) u92 92),Z2700,Z2700⟩,⟨Z3412,(R Z7673 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3686,Z7833,(R u65 Z227 65)⟩,⟨Z1283,Z4836,Z1283,Z1283⟩,⟨Z2138,Z6110,Z2138,Z2138⟩,⟨(R u113 Z2955 113),(R Z7107 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3986 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R (R Z5313 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2326,(R Z6472 u92 92),Z2326,Z2326⟩,⟨(R u116 Z3114 116),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z691,(R (R Z4292 u22 22) u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5388 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3253 127),(R Z7567 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4546,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R Z5710 u106 106),Z1911,Z1911⟩,⟨Z2755,Z6962,Z2755,Z2755⟩,⟨Z3491,Z7710,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R (R Z7749 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z1063,(R Z4650 u106 106),Z1063,Z1063⟩,⟨Z1955,(R Z5771 u106 106),Z1955,Z1955⟩,⟨Z2806,Z6995,Z2806,Z2806⟩⟩,⟨⟨(R Z294 u86 86),Z3763,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1304,(R (R Z5079 u22 22) u86 86),Z1304,Z1304⟩,⟨Z2159,Z6166,Z2159,Z2159⟩,⟨Z2992,(R (R Z7154 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z510 u106 106),Z4136,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1512,(R (R Z5334 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2357,Z6554,Z2357,Z2357⟩,⟨Z3185,(R Z7321 u83 83),Z3185,Z3185⟩⟩,⟨⟨Z716,Z4368,Z716,Z716⟩,⟨Z1761,Z5420,Z1761,Z1761⟩,⟨(R u113 Z2575 113),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R (R Z7776 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u88 Z1165 88),Z4728,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1977,(R Z5846 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R (R Z7021 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3832,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,Z5114,Z1343,Z1343⟩,⟨Z2236,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2236,Z2236⟩,⟨(R u63 Z3036 63),(R Z7216 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R Z4255 u22 22) u86 86),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R Z1547 u86 86),(R (R Z5353 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2394,(R (R Z6646 u40 40) u104 104),Z2394,Z2394⟩,⟨Z3214,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z743 79),(R Z4442 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,Z5542,Z1812,Z1812⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6873 u68 68),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3351,(R Z7650 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3651,Z7814,(R Z163 u12 12)⟩,⟨Z1257,(R (R Z4794 u22 22) u86 86),Z1257,Z1257⟩,⟨Z2083,(R Z6056 u92 92),Z2083,Z2083⟩,⟨Z2912,(R Z7049 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5158 u106 106),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u76 Z2278 76),Z6410,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3092 u52 52),(R Z7244 u82 82),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4276 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1619,(R (R Z5373 u22 22) u86 86),Z1619,Z1619⟩,⟨(R u49 Z2511 49),(R Z6730 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),(R Z7425 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4504,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1871,(R Z5636 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6913 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3451,(R Z7681 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3704,Z7839,(R u65 Z238 65)⟩,⟨Z1288,Z4857,Z1288,Z1288⟩,⟨Z2142,(R Z6124 u92 92),Z2142,Z2142⟩,⟨Z2965,(R Z7116 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z455,Z3996,Z455,Z455⟩,⟨Z1481,(R (R Z5317 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2338,(R Z6490 u92 92),Z2338,Z2338⟩,⟨(R u63 Z3126 63),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,(R (R Z4301 u22 22) u86 86),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5395 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3257 127),(R Z7576 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z4562 u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1919,Z5723,Z1919,Z1919⟩,⟨(R Z2775 u22 22),(R Z6971 u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3498,(R (R Z7714 u40 40) u104 104),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,Z7725,(R u1 Z6 1)⟩,⟨Z935,(R Z4596 u106 106),Z935,Z935⟩,⟨Z1929,Z5744,Z1929,Z1929⟩,⟨Z2781,(R Z6980 u92 92),Z2781,Z2781⟩⟩,⟨⟨Z258,Z3719,Z7851,Z258⟩,⟨Z1293,(R Z4884 u106 106),Z1293,Z1293⟩,⟨Z2147,Z6134,Z2147,Z2147⟩,⟨Z2977,(R (R Z7130 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R Z482 u12 12),Z4020,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1495,(R (R Z5322 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2344,Z6532,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z7281 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z704,(R (R Z4308 u22 22) u86 86),Z704,Z704⟩,⟨Z1727,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1727,Z1727⟩,⟨(R u49 Z2546 49),(R Z6808 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,Z7755,(R u65 Z30 65)⟩,⟨(R Z1071 u86 86),(R Z4666 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1960,(R Z5789 u106 106),Z1960,Z1960⟩,⟨(R u63 Z2820 63),(R (R Z7002 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z299 u86 86),Z3774,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1320,(R (R Z5085 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2198,(R Z6184 u82 82),Z2198,Z2198⟩,⟨Z3006,Z7162,Z3006,Z3006⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4158,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1525 u22 22),(R (R Z5340 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u48 Z2362 48),(R (R Z6574 u40 40) u104 104),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3197,(R (R Z7342 u83 83) u92 92),Z3197,Z3197⟩⟩,⟨⟨Z721,(R Z4394 u106 106),Z721,Z721⟩,⟨Z1782,Z5513,Z1782,Z1782⟩,⟨(R u49 Z2610 49),(R Z6847 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3299 127),Z7629,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7785,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4757,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5986 u68 68),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2881 u24 24) u52 52),Z7032,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1361,(R Z5131 u106 106),Z1361,Z1361⟩,⟨Z2242,(R Z6304 u92 92),Z2242,Z2242⟩,⟨(R u127 Z3051 127),(R Z7226 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R Z4262 u22 22) u86 86),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R Z1552 u86 86),(R (R Z5361 u22 22) u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6666,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3219,(R Z7387 u83 83),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z748 79),Z4460,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,(R Z5559 u106 106),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6883 u68 68),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3375,(R Z7663 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3665,(R (R Z7822 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1265,Z4815,Z1265,Z1265⟩,⟨Z2109,(R (R Z6076 u40 40) u104 104),Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R Z7062 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3883,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1453,(R Z5172 u106 106),Z1453,Z1453⟩,⟨Z2303,Z6446,Z2303,Z2303⟩,⟨(R Z3097 u52 52),(R Z7251 u82 82),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4282 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R (R Z5380 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2525 113),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),Z7451,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4526 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,Z5658,Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,(R (R Z7690 u40 40) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3536,(R (R Z7734 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R Z941 u20 20),(R Z4624 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1933,Z5755,Z1933,Z1933⟩,⟨Z2796,(R (R Z6985 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z275,Z3742,Z275,Z275⟩,⟨Z1297,Z4897,Z1297,Z1297⟩,⟨Z2151,(R (R Z6144 u40 40) u104 104),Z2151,Z2151⟩,⟨Z2984,Z7136,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z486 76),Z4040,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1500,(R (R Z5327 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u48 Z2349 48),(R (R Z6541 u40 40) u104 104),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3162 127),(R Z7286 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,(R (R Z4312 u22 22) u86 86),Z709,Z709⟩,⟨Z1734,(R (R Z5407 u22 22) u86 86),Z1734,Z1734⟩,⟨(R u49 Z2550 49),(R (R Z6818 u68 68) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),Z7603,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7761,(R u1 Z36 1)⟩,⟨Z1129,Z4684,Z1129,Z1129⟩,⟨Z1970,(R Z5800 u106 106),Z1970,Z1970⟩,⟨(R u127 Z2834 127),Z7012,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3817,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5103,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2214 u47 47),(R Z6194 u82 82),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3014 u106 106),(R (R Z7177 u82 82) u83 83),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4168,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1532,(R (R Z5344 u22 22) u86 86),Z1532,Z1532⟩,⟨Z2366,Z6600,Z2366,Z2366⟩,⟨Z3203,(R Z7352 u83 83),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z727 15),Z4412,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1796,(R Z5525 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2632 113),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3319,(R Z7638 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R (R Z7797 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4786 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2019,(R Z6006 u68 68),Z2019,Z2019⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R Z7041 u82 82) u92 92),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R Z375 u40 40),Z3864,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5143,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u48 Z2248 48),Z6334,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4267 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5365 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6684,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3223,Z7414,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z752 79),Z4480,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1833,Z5593,Z1833,Z1833⟩,⟨(R u116 (R u84 Z2692 84) 116),Z6895,(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3395,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3680,(R (R Z7828 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1274,Z4825,Z1274,Z1274⟩,⟨(R Z2134 u106 106),Z6096,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z7098,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3930,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1465,(R Z5177 u106 106),Z1465,Z1465⟩,⟨(R Z2317 u47 47),(R Z6456 u92 92),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u116 Z3108 116),(R Z7256 u82 82),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z688,(R (R (R Z4287 u22 22) u86 86) u106 106),Z688,Z688⟩,⟨(R Z1655 u92 92),(R (R Z5384 u22 22) u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2529 113),(R Z6747 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),(R (R Z7472 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z811,Z4534,Z811,Z811⟩,⟨Z1905,(R Z5691 u106 106),Z1905,Z1905⟩,⟨(R u113 Z2745 113),(R Z6959 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,Z7696,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,Z7746,(R u65 Z21 65)⟩,⟨(R Z1045 u22 22),Z4640,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1943,(R Z5761 u106 106),Z1943,Z1943⟩,⟨(R Z2803 u86 86),Z6992,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z286,Z3760,Z286,Z286⟩,⟨Z1301,(R (R Z5076 u22 22) u86 86),Z1301,Z1301⟩,⟨Z2155,Z6152,Z2155,Z2155⟩,⟨Z2989,(R (R Z7145 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4127 u22 22) u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1506,(R (R Z5331 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2353,Z6548,Z2353,Z2353⟩,⟨(R u127 Z3166 127),(R Z7298 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z713,(R Z4344 u106 106),Z713,Z713⟩,⟨Z1751,(R (R Z5416 u22 22) u86 86),Z1751,Z1751⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7612 u40 40) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7768,(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),Z4700,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1974 u104 104),(R Z5818 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z7017 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3829,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1339 u82 82),Z5107,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2223,(R Z6212 u82 82),Z2223,Z2223⟩,⟨Z3018,(R (R Z7183 u82 82) u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z4188,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1539,(R (R Z5349 u22 22) u86 86),Z1539,Z1539⟩,⟨Z2382,(R (R Z6632 u40 40) u104 104),Z2382,Z2382⟩,⟨Z3211,(R Z7361 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z735 15),Z4426,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1800,Z5534,Z1800,Z1800⟩,⟨(R u116 (R u84 Z2680 84) 116),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3326,(R Z7646 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R (R Z7802 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1236,(R (R Z4790 u22 22) u86 86),Z1236,Z1236⟩,⟨(R Z2027 u104 104),(R Z6036 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u116 Z2896 116),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u88 Z382 88),Z3874,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1398,Z5148,Z1398,Z1398⟩,⟨(R u48 Z2259 48),(R Z6404 u92 92),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3075,(R (R Z7237 u82 82) u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4271 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5370 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z6714 u68 68) u82 82),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3227,Z7422,Z3227,Z3227⟩⟩,⟨⟨Z758,Z4490,Z758,Z758⟩,⟨(R u116 Z1852 116),Z5605,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2706 49),(R Z6907 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3417,(R Z7674 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3688,Z7835,(R u65 Z232 65)⟩,⟨Z1285,Z4838,Z1285,Z1285⟩,⟨Z2139,Z6118,Z2139,Z2139⟩,⟨(R u113 Z2956 113),(R Z7108 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3987 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R (R Z5314 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2328,(R Z6478 u92 92),Z2328,Z2328⟩,⟨(R Z3120 u92 92),(R Z7270 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z692,(R (R Z4294 u22 22) u86 86),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5389 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3254 127),(R Z7568 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4548,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,Z5715,Z1912,Z1912⟩,⟨Z2764,(R (R Z6964 u40 40) u104 104),Z2764,Z2764⟩,⟨Z3493,Z7711,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R (R Z7750 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z1064,(R Z4652 u106 106),Z1064,Z1064⟩,⟨Z1956,(R Z5772 u106 106),Z1956,Z1956⟩,⟨(R u63 Z2808 63),Z6996,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z295,Z3764,Z295,Z295⟩,⟨Z1305,(R (R Z5080 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2162,Z6168,Z2162,Z2162⟩,⟨Z2995,(R (R Z7156 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,⟨Z1513,(R (R Z5335 u22 22) u86 86),Z1513,Z1513⟩,⟨Z2358,Z6562,Z2358,Z2358⟩,⟨Z3188,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3188,Z3188⟩⟩,⟨⟨Z717,Z4372,Z717,Z717⟩,⟨(R Z1762 u106 106),(R Z5424 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2594,(R Z6842 u68 68),Z2594,Z2594⟩,⟨(R u127 Z3292 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R (R Z7777 u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z1171,Z4732,Z1171,Z1171⟩,⟨Z1989,(R Z5851 u106 106),Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z7023,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1344,Z5116,Z1344,Z1344⟩,⟨Z2237,(R Z6272 u83 83),Z2237,Z2237⟩,⟨(R u63 Z3037 63),(R Z7217 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z4256 u22 22) u86 86),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R Z1548 u86 86),(R (R Z5354 u22 22) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6648 u40 40) u104 104),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3215,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z744 79),(R Z4444 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z5543,Z1813,Z1813⟩,⟨(R u116 Z2684 116),(R Z6876 u68 68),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3352,(R Z7651 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3652,Z7817,(R Z164 u20 20)⟩,⟨Z1259,(R (R Z4796 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2084,Z6058,Z2084,Z2084⟩,⟨(R u49 Z2914 49),(R Z7051 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5160,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u76 Z2288 76),Z6412,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3093 u52 52),(R Z7247 u82 82),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4277 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1625,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1625,Z1625⟩,⟨(R u49 Z2514 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3233 63),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4512,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1873,Z5640,Z1873,Z1873⟩,⟨(R u113 Z2727 113),(R Z6915 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3452,(R Z7683 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3708,Z7842,(R u65 Z239 65)⟩,⟨Z1289,Z4858,Z1289,Z1289⟩,⟨Z2143,Z6126,Z2143,Z2143⟩,⟨Z2966,(R Z7117 u92 92),Z2966,Z2966⟩⟩,⟨⟨Z459,Z4000,Z459,Z459⟩,⟨Z1482,(R (R Z5318 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2339,(R Z6492 u92 92),Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,(R (R Z4302 u22 22) u86 86),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z6769 u68 68) u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3258 127),(R Z7577 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z4564 u106 106),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1920,(R Z5733 u106 106),Z1920,Z1920⟩,⟨(R Z2776 u22 22),(R Z6972 u92 92),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3500,(R (R Z7716 u40 40) u104 104),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,Z7726,(R u1 Z8 1)⟩,⟨Z937,Z4600,Z937,Z937⟩,⟨Z1930,Z5750,Z1930,Z1930⟩,⟨Z2787,(R Z6981 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z262,Z3724,Z262,Z262⟩,⟨Z1294,(R Z4887 u106 106),Z1294,Z1294⟩,⟨Z2148,Z6136,Z2148,Z2148⟩,⟨Z2978,Z7131,Z2978,Z2978⟩⟩,⟨⟨(R Z483 u12 12),(R Z4024 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1496,(R (R Z5324 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2345,Z6534,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z7282 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z705,(R (R Z4309 u22 22) u86 86),Z705,Z705⟩,⟨Z1729,(R (R Z5403 u22 22) u86 86),Z1729,Z1729⟩,⟨(R u49 Z2547 49),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),Z7595,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7757,(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R Z4668 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1967,(R Z5796 u106 106),Z1967,Z1967⟩,⟨(R u63 Z2823 63),Z7007,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z300,Z3810,Z300,Z300⟩,⟨Z1321,(R (R Z5086 u22 22) u86 86),Z1321,Z1321⟩,⟨(R Z2210 u47 47),(R (R Z6186 u82 82) u92 92),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3009,Z7163,Z3009,Z3009⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4160,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1527,(R (R Z5341 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u48 Z2363 48),(R (R Z6576 u40 40) u104 104),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3198,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z722,(R Z4396 u106 106),Z722,Z722⟩,⟨Z1788,(R Z5514 u106 106),Z1788,Z1788⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨(R Z3316 u112 112),(R Z7633 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3633,Z7792,(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 Z1216 88),Z4767,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5990 u68 68),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z7033,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z349,Z3858,Z349,Z349⟩,⟨Z1364,Z5135,Z1364,Z1364⟩,⟨(R u48 Z2243 48),Z6310,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3056 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,(R (R Z4263 u22 22) u86 86),Z618,Z618⟩,⟨Z1553,(R (R Z5362 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6670,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,(R Z7390 u83 83),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z749 79),Z4462,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1820,(R Z5566 u106 106),Z1820,Z1820⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6884 u82 82),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3378,(R Z7665 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3668,(R (R Z7823 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z1267,Z4816,Z1267,Z1267⟩,⟨(R Z2130 u106 106),Z6078,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),(R Z7067 u83 83),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3885,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1454,(R Z5173 u106 106),Z1454,Z1454⟩,⟨Z2304,Z6448,Z2304,Z2304⟩,⟨(R u116 Z3099 116),(R Z7252 u82 82),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z669,(R (R Z4284 u22 22) u86 86),Z669,Z669⟩,⟨(R Z1631 u24 24),(R (R Z5381 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2526 113),(R Z6742 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7454 u40 40) u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4528 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1899,Z5660,Z1899,Z1899⟩,⟨(R u113 Z2739 113),(R Z6930 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,Z7692,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,Z7739,(R u1 Z18 1)⟩,⟨Z1023,Z4628,Z1023,Z1023⟩,⟨Z1934,Z5756,Z1934,Z1934⟩,⟨Z2800,Z6987,Z2800,Z2800⟩⟩,⟨⟨Z277,Z3756,Z277,Z277⟩,⟨Z1298,(R (R Z5073 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2152,Z6146,Z2152,Z2152⟩,⟨Z2986,(R (R Z7138 u40 40) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z488 76),Z4048,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1501,(R (R Z5328 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u48 Z2350 48),(R (R Z6542 u40 40) u104 104),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3163 127),(R Z7289 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4316,Z710,Z710⟩,⟨Z1735,(R (R Z5409 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u49 Z2551 49),(R (R Z6819 u68 68) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),Z7604,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,Z7762,(R u1 Z37 1)⟩,⟨Z1141,Z4686,Z1141,Z1141⟩,⟨(R Z1971 u104 104),(R Z5801 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2837 127),Z7014,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3823,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5104,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2217,(R Z6196 u82 82),Z2217,Z2217⟩,⟨(R Z3015 u106 106),(R (R Z7178 u82 82) u83 83),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4170,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1533,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1533,Z1533⟩,⟨Z2367,(R (R Z6602 u40 40) u104 104),Z2367,Z2367⟩,⟨Z3208,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),Z4420,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1797,Z5531,Z1797,Z1797⟩,⟨(R u113 Z2634 113),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,(R Z7642 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R (R Z7798 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u88 Z1228 88),(R (R Z4787 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2022,(R Z6026 u68 68),Z2022,Z2022⟩,⟨(R u116 Z2886 116),(R Z7042 u82 82),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3866,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),Z5145,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2250,Z6346,Z2250,Z2250⟩,⟨(R u127 Z3063 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4268 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6698,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3224,(R (R Z7416 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z753 79),Z4482,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5598,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u116 (R u84 Z2693 84) 116),Z6900,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3397,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3683,(R (R Z7829 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1277,Z4827,Z1277,Z1277⟩,⟨Z2135,Z6098,Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3946 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1467,Z5186,Z1467,Z1467⟩,⟨(R Z2318 u47 47),(R Z6462 u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3109,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3109,Z3109⟩⟩,⟨⟨Z689,(R (R (R Z4288 u22 22) u86 86) u106 106),Z689,Z689⟩,⟨Z1659,(R (R Z5385 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u113 Z2530 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3251 127),(R (R Z7473 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4536,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,Z5706,Z1906,Z1906⟩,⟨Z2750,Z6960,Z2750,Z2750⟩,⟨Z3488,(R (R Z7698 u40 40) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,Z7747,(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),Z4646,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1944,(R Z5768 u106 106),Z1944,Z1944⟩,⟨(R Z2804 u86 86),Z6993,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z288,Z3761,Z288,Z288⟩,⟨Z1302,(R (R Z5077 u22 22) u86 86),Z1302,Z1302⟩,⟨Z2156,Z6154,Z2156,Z2156⟩,⟨Z2990,(R (R Z7152 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4128 u22 22) u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1507,(R (R Z5332 u22 22) u86 86),Z1507,Z1507⟩,⟨Z2354,Z6550,Z2354,Z2354⟩,⟨Z3177,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z714,Z4348,Z714,Z714⟩,⟨(R Z1759 u106 106),(R (R Z5417 u22 22) u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2572 113),(R Z6835 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),(R (R Z7613 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R (R Z7769 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R u88 Z1158 88),Z4708,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1975,(R Z5838 u106 106),Z1975,Z1975⟩,⟨(R u127 Z2847 127),(R (R Z7018 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5108 u106 106),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2224,(R Z6228 u82 82),Z2224,Z2224⟩,⟨(R u63 Z3024 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4253 u22 22) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1542,(R (R Z5350 u22 22) u86 86),Z1542,Z1542⟩,⟨Z2383,(R (R Z6636 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3212,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4436,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1808,(R Z5535 u106 106),Z1808,Z1808⟩,⟨(R u116 Z2681 116),(R Z6869 u68 68),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3327,(R Z7647 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3647,Z7804,(R (R Z139 u68 68) u83 83)⟩,⟨Z1247,(R (R (R Z4792 u22 22) u86 86) u106 106),Z1247,Z1247⟩,⟨(R Z2028 u104 104),Z6050,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z7047 u82 82),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u88 Z393 88),Z3875,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1401,(R Z5150 u106 106),Z1401,Z1401⟩,⟨Z2276,Z6406,Z2276,Z2276⟩,⟨Z3084,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4272 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5371 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6721 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3228,(R Z7423 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z760 15),Z4492,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u116 Z1858 116),(R Z5610 u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u49 Z2707 49),(R Z6909 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3418,(R Z7676 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3697,Z7836,(R u65 Z233 65)⟩,⟨Z1286,Z4848,Z1286,Z1286⟩,⟨Z2140,Z6120,Z2140,Z2140⟩,⟨(R u113 Z2958 113),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3988 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,(R (R Z5315 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2329,(R Z6486 u92 92),Z2329,Z2329⟩,⟨Z3124,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z693,(R (R Z4295 u22 22) u86 86),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3255 127),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4552,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1913,Z5716,Z1913,Z1913⟩,⟨Z2767,Z6966,Z2767,Z2767⟩,⟨Z3495,(R (R Z7712 u40 40) u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R (R Z7752 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z1065,(R Z4654 u106 106),Z1065,Z1065⟩,⟨Z1957,(R Z5773 u106 106),Z1957,Z1957⟩,⟨(R u63 Z2811 63),Z6997,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z296 u86 86),Z3765,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1306,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1306,Z1306⟩,⟨Z2189,(R (R Z6172 u82 82) u83 83),Z2189,Z2189⟩,⟨Z2998,(R (R Z7157 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z525 15),Z4146,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1516,(R (R Z5337 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u48 Z2359 48),Z6564,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3194,(R (R Z7332 u83 83) u92 92),Z3194,Z3194⟩⟩,⟨⟨Z718,Z4376,Z718,Z718⟩,⟨(R Z1763 u106 106),(R Z5489 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2606 49),(R Z6843 u68 68),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3294 127),Z7618,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R (R Z7778 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R Z1181 u83 83),(R (R Z4752 u22 22) u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z1990,Z5855,Z1990,Z1990⟩,⟨Z2855,Z7026,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3847,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1349,(R Z5120 u106 106),Z1349,Z1349⟩,⟨Z2238,(R Z6292 u83 83),Z2238,Z2238⟩,⟨(R u127 Z3045 127),(R Z7218 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z4258 u22 22) u86 86),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1549,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1549,Z1549⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6650 u40 40) u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3216,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z745 79),Z4446,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,(R Z5544 u106 106),Z1814,Z1814⟩,⟨(R u116 Z2685 116),(R Z6877 u68 68),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3357,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3658,(R (R Z7818 u40 40) u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨Z1260,(R (R Z4797 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2087,Z6062,Z2087,Z2087⟩,⟨(R u49 Z2920 49),(R Z7052 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5163,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6422 u40 40) u104 104),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3094,(R Z7248 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4278 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R (R Z5376 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2515 49),(R Z6735 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R (R Z7437 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4516,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1885,Z5641,Z1885,Z1885⟩,⟨(R u113 Z2731 113),(R Z6916 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3454,(R Z7684 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z244,Z3710,Z7844,Z244⟩,⟨Z1290,Z4859,Z1290,Z1290⟩,⟨Z2144,Z6128,Z2144,Z2144⟩,⟨Z2968,(R (R Z7121 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨Z465,Z4004,Z465,Z465⟩,⟨Z1490,(R (R Z5319 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2340,Z6494,Z2340,Z2340⟩,⟨(R u63 Z3128 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R (R Z4303 u22 22) u86 86),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3259 127),(R (R Z7581 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z4568,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1922,(R Z5736 u106 106),Z1922,Z1922⟩,⟨(R Z2777 u22 22),(R Z6974 u92 92),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3505,(R (R Z7717 u40 40) u104 104),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34833 ok34833)
