import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s28400 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309933) (lf 114360350244902) (lf 90117)) (node (lf 127005875364007) (lf 9297969740255699828752) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898653840) (lf 1008911876090298432) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007157) (lf 120960238477404) (lf 2007157) (lf 2007157))) (node (node (lf 79174032212100) (lf 1135014318145765392) (lf 9003056051943247773766) (lf 79174032212100)) (node (lf 3557072917) (lf 8855256894083166552088) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029675210) (lf 8265123242996786741326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 936839991085285384) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465171) (lf 918841538447507508) (lf 29139004465171) (lf 29139004465171)) (node (lf 16980025501) (lf 8265006121918684200988) (lf 16980025501) (lf 16980025501)) (node (lf 876647) (lf 107758515421196) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 115454224138252) (lf 3260675) (lf 3260675))) (node (node (lf 10477894764999764770828) (lf 927853686511222860) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291179273090748661770) (lf 864790089333997620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880548) (lf 105014500868134) (lf 136355549880548) (lf 136355549880548)) (node (lf 3178821) (lf 990873289130475540) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3449251) (lf 990907372917112874) (lf 1335435)) (node (lf 1333122666856742920) (lf 1134986279256653840) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 2007251) (lf 8855401031261475225664) (lf 2007251) (lf 2007251)) (node (lf 16712114357) (lf 120953527591004) (lf 16712114357) (lf 16712114357))) (node (node (lf 9887580933094851559428) (lf 1008913529116033048) (lf 127557308350568) (lf 9887580933094851559428)) (node (lf 1107989974220062870) (lf 9298023787849274884120) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12839492374438441861196) (lf 9150666047623862812768) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1056891) (lf 8117369107938839773192) (lf 1056891) (lf 1056891))) (node (node (lf 10537312389) (lf 1080963977066709046) (lf 10537312389) (lf 10537312389)) (node (lf 581699) (lf 9298086840443081441308) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1004393986301149204) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 990902974870536204) (lf 3522833) (lf 3522833))) (node (node (lf 778263) (lf 1135020368882270286) (lf 778263) (lf 778263)) (node (lf 42336231399437) (lf 7896125296833490157620) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314358860) (lf 108864469516330) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3162443) (lf 120952453414948) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 9003056040948131495986) (lf 10000343173)) (node (lf 16174817455) (lf 6715317487938654404632) (lf 16174817455) (lf 16174817455)) (node (lf 1098999269451923604) (lf 1117004865827602504) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130791) (lf 114358336192520) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 981874339434151964) (lf 13892722831) (lf 13892722831)) (node (lf 8120606745) (lf 8043744270026546003992) (lf 8120606745) (lf 8120606745)) (node (lf 15101304989) (lf 105012487602184) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 9002902895471056437256) (lf 2056383) (lf 2056383))) (node (node (lf 1253401) (lf 963877535526600768) (lf 1253401) (lf 1253401)) (node (lf 1026932878448541828) (lf 6862999539014284247086) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 81371108990996) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 81366679322644) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627507527822) (lf 1135043458626453624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120960239378634) (lf 9298276004821570879540) (lf 120960239378634) (lf 120960239378634)) (node (lf 16040714415) (lf 114362363404356) (lf 16040714415) (lf 16040714415)) (node (lf 3342675) (lf 1098986069003108388) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 8560235113882099269700) (lf 13355835527)) (node (lf 100617462112403) (lf 9297942723055982067736) (lf 100617462112403) (lf 100617462112403)) (node (lf 1843353) (lf 8265069198701746569292) (lf 1843353) (lf 1843353)) (node (lf 17249018101) (lf 8559955857719852957704) (lf 17249018101) (lf 17249018101))) (node (node (lf 14026940553) (lf 918841538044854318) (lf 14026940553) (lf 14026940553)) (node (lf 12953542813) (lf 7084360458003596869660) (lf 12953542813) (lf 12953542813)) (node (lf 1827031) (lf 1004423672310235144) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 990866692060708872) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107127819) (lf 1135012667535654947) (lf 6107127819) (lf 6107127819)) (node (lf 8486466157489704943750) (lf 1135002771931070510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 13960208420) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227955) (lf 9002812830075578630164) (lf 3227955) (lf 3227955))) (node (node (lf 12953329817) (lf 7084252365015470014480) (lf 12953329817) (lf 12953329817)) (node (lf 8781650092016033906830) (lf 864793387868880954) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1044943978019749958) (lf 1990771) (lf 1990771)) (node (lf 3408225) (lf 990907372917112868) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3408241) (lf 9003056034351061729318) (lf 155659)) (node (lf 1035927981061849222) (lf 864770298124697616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026183699) (lf 7600977398250670227520) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250681444) (lf 13959528543) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1138699) (lf 810737553325326360) (lf 8117513259410799607882) (lf 1138699)) (node (lf 12148170901) (lf 837753098406936600) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956382669815962) (lf 9298167932724164952142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 9002758780282980319240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836931263069331474) (lf 1008913530995081268) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 516155) (lf 918820090991411228) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 13959421964) (lf 1925349) (lf 1925349)) (node (lf 3408135) (lf 134148203511820) (lf 3408135) (lf 3408135))) (node (node (lf 10537361557) (lf 1080976073842098252) (lf 10537361557) (lf 10537361557)) (node (lf 113813212455051) (lf 8043645206227906461748) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742763) (lf 1004410480183771174) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 801731996492808228) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7748515314347014651954) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 7896134284241535614992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832787605) (lf 9150566950839874437184) (lf 14832787605) (lf 14832787605)) (node (lf 16443547829) (lf 1099005865245966440) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797112474035109892) (lf 1135014318682636312) (lf 990907373990936658) (lf 9887797112474035109892)) (node (lf 8120623157) (lf 1080947480969412632) (lf 8120623157) (lf 8120623157)) (node (lf 15101305051) (lf 105012487356424) (lf 15101305051) (lf 15101305051)) (node (lf 1007711) (lf 7305793433487435923464) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 1135014320695902262) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 9150548916650155622428) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1004410478975811604) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 120960238452748) (lf 3293461) (lf 3293461))) (node (node (lf 1319063) (lf 1135024766928781398) (lf 1319063) (lf 1319063)) (node (lf 59929625468997) (lf 9150503893848021368884) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211023) (lf 127558314950698) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 891810587452260388) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 113262784528419) (lf 8117459212916736180292) (lf 1105927)) (node (lf 1974417) (lf 7895909108658213191704) (lf 1974417) (lf 1974417)) (node (lf 12618104422856248573974) (lf 1117005965339246664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 74774038544392) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 1080971123422527516) (lf 13892706439) (lf 13892706439)) (node (lf 991257) (lf 8265123213309972791320) (lf 991257) (lf 991257)) (node (lf 16980353229) (lf 882810539452432392) (lf 16980353229) (lf 16980353229)) (node (lf 1958111) (lf 909801898767892488) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 981891934036115520) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 56630687899719) (lf 9297969756748374245422) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577798375) (lf 122606686879780) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 945837291111481364) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 6862873421732043227152) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 7600923349557583544374) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 1044942878508122180) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490135) (lf 1098987168514752548) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7305658333200028598407) (lf 918823943845543952) (lf 9003056050843736145988) (lf 7305658333200028598407)) (node (lf 6863008549520194945170) (lf 7527082313574408159256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 8265123241897275113548) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 74769609555976) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 1116988376039227438) (lf 3422724115) (lf 3422724115)) (node (lf 16980074677) (lf 7896017197248293535772) (lf 16980074677) (lf 16980074677)) (node (lf 1585320401457348640) (lf 122604674187272) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050849) (lf 1098953083654602760) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 112163272884296) (lf 12550643867) (lf 12550643867)) (node (lf 57729259970569) (lf 9150512897748741242926) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 122609640030244) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 882786898073387028) (lf 3391803) (lf 3391803))) (node (node (lf 8265006124671490523280) (lf 9150287701274697891856) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 132506252353743) (lf 8855301948771138011194) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986896947) (lf 122608834936902) (lf 7986896947) (lf 7986896947)) (node (lf 3514795) (lf 1044956066809085988) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 891820483057057834) (lf 1204357)) (node (lf 7046750245) (lf 8043645186436697161744) (lf 7046750245) (lf 7046750245)) (node (lf 12470512453668770955282) (lf 8855355995265201438784) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250566708) (lf 990907373118521426) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5033517067) (lf 878307490654584856) (lf 9003056054142271029322) (lf 5033517067)) (node (lf 134152566751380) (lf 864774696171208728) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332555816989) (lf 9298140915524447191126) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619420) (lf 114358336438280) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 99516071190675) (lf 1135014320561684532) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564855) (lf 1116978477548503068) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 127558314950668) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 891820483057057804) (lf 3260685) (lf 3260685))) (node (node (lf 14832345237) (lf 963883583041880142) (lf 14832345237) (lf 14832345237)) (node (lf 8634058124478226456770) (lf 9298023803242437673012) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 137454927306954) (lf 1004418176765280294) (lf 137454927306954) (lf 137454927306954)) (node (lf 3293511) (lf 990883183660941348) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 8117459203021131530290) (lf 2483101701)) (node (lf 11745419407) (lf 9298122862643030704144) (lf 11745419407) (lf 11745419407)) (node (lf 2007261) (lf 9298167925027583557696) (lf 2007261) (lf 2007261)) (node (lf 8121147495) (lf 134155384815724) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973575) (lf 864780749122306076) (lf 1044956067077619804) (lf 1140973575)) (node (lf 450585) (lf 8265060162915189489688) (lf 450585) (lf 450585)) (node (lf 14832853197) (lf 666607518017028104) (lf 14832853197) (lf 14832853197)) (node (lf 2105595) (lf 8560172030501967134728) (lf 2105595) (lf 2105595))) (node (node (lf 5838675991) (lf 1116999922454822970) (lf 5838675991) (lf 5838675991)) (node (lf 55530505183301) (lf 9150566931048665137180) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693605) (lf 1004413777510744084) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 990907372917112844) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 12249052438445024641036) (lf 9150548929844295155764) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194347) (lf 990889780932476978) (lf 16175194347) (lf 16175194347)) (node (lf 3457359) (lf 1044932977064558628) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764852231) (lf 878285499884830736) (lf 8117477227315245695044) (lf 4764852231)) (node (lf 32439284441139) (lf 9150287705672744402968) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 1135026961187029064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 666607514460258312) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 810743593928343587) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957843482) (lf 9298167903037351002136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9298167940976811278492) (lf 909832137216704520) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658067577) (lf 1044949471886901256) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268876937) (lf 1008913531800387648) (lf 10268876937) (lf 10268876937)) (node (lf 98530627489893313900199942) (lf 7527136368864564609070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 122607492284452) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 1098959680723779604) (lf 3244331) (lf 3244331))) (node (node (lf 4362346513) (lf 7600743184681767469072) (lf 4362346513) (lf 4362346513)) (node (lf 114912858300559) (lf 9298023804341949300790) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074449) (lf 122608700719172) (lf 132507192074449) (lf 132507192074449)) (node (lf 3473755) (lf 1044946171204288548) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1677860873) (lf 963877532305375248) (lf 8560199086184591867974) (lf 1677860873)) (node (lf 8929061901273685835922) (lf 8264952076524132401176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 9150593979034708475980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332443) (lf 909801896485879816) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570453523) (lf 819754099167117364) (lf 5570453523) (lf 5570453523)) (node (lf 1581237) (lf 9150395794262824747036) (lf 1581237) (lf 1581237)) (node (lf 15101305041) (lf 1099000913752653832) (lf 15101305041) (lf 15101305041)) (node (lf 17248952545) (lf 990873288056143884) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627467) (lf 123151745351715) (lf 12550627467) (lf 12550627467)) (node (lf 1477237857281671176) (lf 9298276001523035996206) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 108807751488355205487820872) (lf 127556167467044) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 909808495837659156) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 7084360451406527102992) (lf 417827) (lf 417827)) (node (lf 123709085556881) (lf 8265060181606887161914) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846332147) (lf 945866978798223434) (lf 16846332147) (lf 16846332147)) (node (lf 3228003) (lf 1099005860212703268) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 114362765885482) (lf 1204359)) (node (lf 303113) (lf 9298023783451228373008) (lf 303113) (lf 303113)) (node (lf 14698569875) (lf 8855365002464456196160) (lf 14698569875) (lf 14698569875)) (node (lf 139104933028069) (lf 122609640243282) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559947) (lf 927848735823216664) (lf 1098993771758911570) (lf 15944059559947)) (node (lf 135801968418967) (lf 8043645190834743672856) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057741) (lf 9150593986731289870426) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050869) (lf 74774038790152) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537345173) (lf 100066497462326) (lf 10537345173) (lf 10537345173)) (node (lf 1581217) (lf 8855355975473992138780) (lf 1581217) (lf 1581217)) (node (lf 1990891) (lf 134155384815628) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 1044942872669356044) (lf 3408145) (lf 3408145))) (node (node (lf 778273) (lf 1008919579315667022) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 1080962874132201524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630988) (lf 1098983323579875366) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424585) (lf 97859890659364) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 1098992670234017842) (lf 4630618117)) (node (lf 1071961176664227982) (lf 9150666003643397701648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2007189) (lf 963882476215304264) (lf 2007189) (lf 2007189)) (node (lf 7986798679) (lf 801715503818178568) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301985295) (lf 918841536836894748) (lf 5301985295) (lf 5301985295)) (node (lf 4362510361) (lf 7896134288639582126104) (lf 4362510361) (lf 4362510361)) (node (lf 121510733389981) (lf 74773166325768) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105535) (lf 936857583271591944) (lf 2105535) (lf 2105535))) (node (node (lf 12282159251) (lf 918839888039215168) (lf 12282159251) (lf 12282159251)) (node (lf 15369609413) (lf 9298167905236374257692) (lf 15369609413) (lf 15369609413)) (node (lf 16443580645) (lf 1004418175557320724) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 127550597431308) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 1135030264486920288) (lf 1237135) (lf 1237135)) (node (lf 121509793849541) (lf 9150593965840568942644) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 1004411581708681284) (lf 16040943823) (lf 16040943823)) (node (lf 3195219) (lf 909834881834975268) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10134560903) (lf 878300893047848976) (lf 990906280384888900) (lf 10134560903)) (node (lf 63225878437907) (lf 7084333434206809341976) (lf 63225878437907) (lf 63225878437907)) (node (lf 16711950551) (lf 1117024657037197384) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554793) (lf 7453151213295266594824) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971768328) (lf 819750800632234030) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001260109979) (lf 6641611578635998052380) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 1004418174752014344) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 8560235080896750436360) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378259) (lf 1080971125838446656) (lf 1946378259) (lf 1946378259)) (node (lf 1035945575865442498) (lf 9150449847353957941294) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 108864469516324) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 936846588960456724) (lf 3359023) (lf 3359023))) (node (node (lf 10805813393) (lf 8855121781696298680336) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125297862) (lf 8265060179407863906358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248952553) (lf 122609506762822) (lf 17248952553) (lf 17248952553)) (node (lf 3277149) (lf 120960238452772) (lf 3277149) (lf 3277149)))) (node (node (node (lf 84122371432583) (lf 1008913528579162128) (lf 1098992671576195142) (lf 84122371432583)) (node (lf 7852171315) (lf 7084369463003828371480) (lf 7852171315) (lf 7852171315)) (node (lf 121510733373595) (lf 8043744299713359953998) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 74774038741000) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 864790095440904244) (lf 14161240211) (lf 14161240211)) (node (lf 2072769) (lf 7084387479601361141788) (lf 2072769) (lf 2072769)) (node (lf 9445746397716005126304) (lf 6375637004) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162371) (lf 97859890610188) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 131948912115779) (lf 1286173) (lf 1286173)) (node (lf 50032947060747) (lf 9150404814656219037748) (lf 50032947060747) (lf 50032947060747)) (node (lf 1117024664621465828) (lf 14966161444) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473729) (lf 114359142285332) (lf 3473729) (lf 3473729))) (node (node (lf 1368103) (lf 8043591143241168617488) (lf 1368103) (lf 1368103)) (node (lf 1008921229322190992) (lf 918839882200711232) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577880243) (lf 122609103372362) (lf 16577880243) (lf 16577880243)) (node (lf 3211625) (lf 9002812839971183280166) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 1098992669428711462) (lf 155653)) (node (lf 819750800901554310) (lf 7084369458605781860368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728595) (lf 1080969471201968192) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 122610312151132) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 83572078723204) (lf 878287699444989976) (lf 990906280787542090) (lf 83572078723204)) (node (lf 7852171301) (lf 9150404799263056248856) (lf 7852171301) (lf 7852171301)) (node (lf 8191345281055680184474) (lf 9298140911126400680014) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 8117315064743311228936) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944596496389) (lf 927848737702264884) (lf 15944596496389) (lf 15944596496389)) (node (lf 2072733) (lf 8855301932278463594524) (lf 2072733) (lf 2072733)) (node (lf 942187) (lf 122608700391436) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 120952453365772) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 963882483530252364) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233316286277107722) (lf 7527136372163099492404) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 860285396503117862) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 1044916484659019796) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3473785) (lf 7305793456577180106802) (lf 1597579)) (node (lf 32438747488267) (lf 7896125277042280857616) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728661) (lf 9150548936441364922432) (lf 1728661) (lf 1728661)) (node (lf 16980549861) (lf 127556167499880) (lf 16980549861) (lf 16980549861))) (node (node (lf 81000833945388945089052676) (lf 1080971123154092056) (lf 1099005866386817128) (lf 81000833945388945089052676)) (node (lf 9076653868811560468630) (lf 918817891968155672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406604316) (lf 9298240000213807661152) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056879) (lf 8560090965708674318344) (lf 1056879) (lf 1056879))) (node (node (lf 12147990677) (lf 1116992774085738550) (lf 12147990677) (lf 12147990677)) (node (lf 614467) (lf 8043744272225569259548) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 122605478952980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 1044946171204288524) (lf 3178773) (lf 3178773))) (node (node (lf 778255) (lf 981902379597906006) (lf 778255) (lf 778255)) (node (lf 59929625469003) (lf 8043699249423435006004) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 13959421994) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 127550328487972) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 1098976173398786098) (lf 13221568645)) (node (lf 16174669969) (lf 7084252369413516525592) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 1135019264605519944) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 945830694041518088) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 981891931620196380) (lf 11745222795) (lf 11745222795)) (node (lf 532505) (lf 8265105198911463276568) (lf 532505) (lf 532505)) (node (lf 139103322218701) (lf 122604673646600) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023663) (lf 7748542312855034740744) (lf 2023663) (lf 2023663))) (node (node (lf 1677910037) (lf 981890277923356707) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 7084360467899201519662) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 122605479493652) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 801722100888141844) (lf 3178789) (lf 3178789))) (node (node (lf 2214830105) (lf 5756068777307456864272) (lf 2214830105) (lf 2214830105)) (node (lf 120960038027460) (lf 7527109351664846848054) (lf 120960038027460) (lf 120960038027460)) (node (lf 8855513644349823500462) (lf 122609506746436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359063) (lf 114362497417252) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 864770297789153296) (lf 8560280149878373056580) (lf 11208417415)) (node (lf 133602945179827) (lf 6715425574329711493144) (lf 133602945179827) (lf 133602945179827)) (node (lf 2039961) (lf 8043744298613848326220) (lf 2039961) (lf 2039961)) (node (lf 16712114409) (lf 666607518889443336) (lf 16712114409) (lf 16712114409))) (node (node (lf 14027071633) (lf 1008901984982138926) (lf 14027071633) (lf 14027071633)) (node (lf 16980123835) (lf 810733699665920028) (lf 16980123835) (lf 16980123835)) (node (lf 1827023) (lf 1044940126038065160) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 9003001974662858768392) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107389979) (lf 1135012670153392192) (lf 6107389979) (lf 6107389979)) (node (lf 57729259987013) (lf 8265060175009817395246) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 14966980644) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277107) (lf 7305793440084505690132) (lf 3277107) (lf 3277107))) (node (node (lf 15100813465) (lf 702640711539064848) (lf 15100813465) (lf 15100813465)) (node (lf 123709085573325) (lf 7527136375461634375738) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679251) (lf 1044957722384859206) (lf 7852679251) (lf 7852679251)) (node (lf 3440993) (lf 1044950569250865188) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 882803388063301674) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 7527136352371890192400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668972421186) (lf 7896125303430559924288) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681396) (lf 134154378182719) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1812045835) (lf 878300893584719896) (lf 8560280153176907939914) (lf 1812045835)) (node (lf 16443154611) (lf 7527109335172172431384) (lf 16443154611) (lf 16443154611)) (node (lf 1810525) (lf 8265123247394833252438) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 882780298319052808) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182836929063844724740) (lf 1080962874132037667) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516143) (lf 981870486714122268) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 115455096930316) (lf 1990885) (lf 1990885)) (node (lf 3457287) (lf 945847186716147724) (lf 3457287) (lf 3457287))) (node (node (lf 14832345243) (lf 1117004870861127756) (lf 14832345243) (lf 14832345243)) (node (lf 129207314784459) (lf 8265006135112823734324) (lf 129207314784459) (lf 129207314784459)) (node (lf 7181262891) (lf 1004411579695415334) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 882796790993436708) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3391869) (lf 8117450195821876772914) (lf 1089541)) (node (lf 1433647) (lf 8043744265628499492880) (lf 1433647) (lf 1433647)) (node (lf 16443400389) (lf 9298140903429819285568) (lf 16443400389) (lf 16443400389)) (node (lf 9298276040563618513076) (lf 1099005860212703327) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9887797112474236461060) (lf 783715955829489692) (lf 9003002015344788996178) (lf 9887797112474236461060)) (node (lf 532535) (lf 1116976278525247512) (lf 532535) (lf 532535)) (node (lf 123709890977997) (lf 122604673400840) (lf 123709890977997) (lf 123709890977997)) (node (lf 974959) (lf 7453367386077380771848) (lf 974959) (lf 974959))) (node (node (lf 1677910035) (lf 878307492936286266) (lf 1677910035) (lf 1677910035)) (node (lf 1663171) (lf 9298122869240100470812) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 891794096455729172) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 127557308317708) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 1008926176385433690) (lf 1319055) (lf 1319055)) (node (lf 51132458639373) (lf 9298077846437966217268) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 134155384815658) (lf 7584210991) (lf 7584210991)) (node (lf 3391821) (lf 114361155076132) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543577607) (lf 136352529055779) (lf 891820485607211076) (lf 1543577607)) (node (lf 16174817425) (lf 8043483061248158040088) (lf 16174817425) (lf 16174817425)) (node (lf 14430134471) (lf 1080981565829988424) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 1098953083653816328) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 1116999920441557020) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 9298140881439586730008) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 1004410478170505224) (lf 14832738461) (lf 14832738461)) (node (lf 1958079) (lf 9002920909869565952008) (lf 1958079) (lf 1958079))) (node (node (lf 10268893333) (lf 1008911876090232867) (lf 10268893333) (lf 10268893333)) (node (lf 47833655336967) (lf 819750794525327406) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257863) (lf 12818137124) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 990873288056274964) (lf 3326245) (lf 3326245))) (node (node (lf 2214797329) (lf 7084234350616960499728) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 8265006136212335362102) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 1044942872669577284) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359067) (lf 114362765885476) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 918841536031588368) (lf 1098986069003436100) (lf 1122313)) (node (lf 8929061901273753084066) (lf 7600869289869380583448) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 9150566957436944203852) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 801715503818375176) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 1116999921649516590) (lf 5570207763) (lf 5570207763)) (node (lf 1532061) (lf 8043591149838238384156) (lf 1532061) (lf 1532061)) (node (lf 12987084341976450695200) (lf 1098953083654234120) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 81366276538380) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698127515) (lf 113262784528456) (lf 14698127515) (lf 14698127515)) (node (lf 1477220814650114056) (lf 9150566940944269787182) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8121098345) (lf 120959097602084) (lf 8121098345) (lf 8121098345)) (node (lf 3473723) (lf 936857584076898324) (lf 3473723) (lf 3473723))) (node (node (lf 303139) (lf 6641611572038928285712) (lf 303139) (lf 303139)) (node (lf 123709085573265) (lf 9150449853951027707962) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255332403) (lf 1098987168514957382) (lf 8255332403) (lf 8255332403)) (node (lf 3539297) (lf 120953527566372) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 114362363183146) (lf 1335429)) (node (lf 319497) (lf 8265006115321614434320) (lf 319497) (lf 319497)) (node (lf 14698602707) (lf 9150503900445091135552) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 1044950569250971730) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 107212584845336) (lf 1098989367538319434) (lf 13624270987)) (node (lf 3691405351) (lf 7527136356769936703512) (lf 3691405351) (lf 3691405351)) (node (lf 68725718605901) (lf 8855446079352376918102) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025499227553884) (lf 945830694041763848) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10268876947) (lf 837769597188259894) (lf 10268876947) (lf 10268876947)) (node (lf 1564847) (lf 1134992876326420508) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 7248535564) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 909834881834975244) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 981897979403911246) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8043708269824413548682) (lf 918833285130944564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930667) (lf 990896932522786854) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342663) (lf 1044926379994693668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 8560181060790966075442) (lf 4630585349)) (node (lf 16040452263) (lf 8265123208911926280208) (lf 16040452263) (lf 16040452263)) (node (lf 1810581) (lf 9150666030031676768320) (lf 1810581) (lf 1810581)) (node (lf 8121147479) (lf 666607512983797768) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 878307490923020316) (lf 3154255887) (lf 3154255887)) (node (lf 991287) (lf 8855355973274968883224) (lf 991287) (lf 991287)) (node (lf 16980353243) (lf 1004384089891045384) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 882780301003620360) (lf 2105591) (lf 2105591))) (node (node (lf 5838659591) (lf 105557948629027) (lf 5838659591) (lf 5838659591)) (node (lf 97926681079912863791333380) (lf 9298140883638609985564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 114359142178836) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 1044950569250865164) (lf 3440925) (lf 3440925))) (node (node (lf 1269903) (lf 1080987066810892384) (lf 1269903) (lf 1269903)) (node (lf 12249124504285601153036) (lf 8265123228703135580212) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194343) (lf 1044940128856637490) (lf 16175194343) (lf 16175194343)) (node (lf 3490127) (lf 97863783039012) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 734172510832263184) (lf 8560199085085080240196) (lf 4765048839)) (node (lf 63225610018867) (lf 9297861658262689251352) (lf 63225610018867) (lf 63225610018867)) (node (lf 1843415) (lf 1080987063388209224) (lf 1843415) (lf 1843415)) (node (lf 2039929) (lf 6567707497755597504520) (lf 2039929) (lf 2039929))) (node (node (lf 1224988445433233416) (lf 810743601377476654) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12550824091) (lf 9150666008041444212760) (lf 12550824091) (lf 12550824091)) (node (lf 1826911) (lf 122609506254856) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 114358336978952) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805780617) (lf 1080969471201902627) (lf 10805780617) (lf 10805780617)) (node (lf 98531217785703672605851654) (lf 8043645202929371578414) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 107764957872164) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 8560036929110215540756) (lf 3260715) (lf 3260715))) (node (node (lf 6509830161) (lf 7895891089861657165840) (lf 6509830161) (lf 6509830161)) (node (lf 114912858267791) (lf 918834384642572342) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194345) (lf 1098986069003329604) (lf 16175194345) (lf 16175194345)) (node (lf 3490139) (lf 111057922768932) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852274697) (lf 981874338628845584) (lf 990906280519106630) (lf 40133852274697)) (node (lf 1482805) (lf 8855247886883911794712) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 9298167931624653324364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266907) (lf 114358336389128) (lf 8255266907) (lf 8255266907))) (node (node (lf 12013707411) (lf 878301994975412276) (lf 12013707411) (lf 12013707411)) (node (lf 12953493661) (lf 7084369465202851627036) (lf 12953493661) (lf 12953493661)) (node (lf 17248821469) (lf 81370235961356) (lf 17248821469) (lf 17248821469)) (node (lf 17248952513) (lf 1044916484389896204) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 123151745351747) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 6863008549512073887796) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 127558314950692) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 945870280889876500) (lf 3375425) (lf 3375425))) (node (node (lf 1368227) (lf 810727102596153360) (lf 1368227) (lf 1368227)) (node (lf 132505178579089) (lf 8265069188806141919290) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443662547) (lf 990902975072010314) (lf 16443662547) (lf 16443662547)) (node (lf 3260771) (lf 134148204101668) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3342709) (lf 115462680231978) (lf 1335431)) (node (lf 860197) (lf 918813493921644560) (lf 860197) (lf 860197)) (node (lf 8929206034056095482002) (lf 9150512907644345892928) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 1099000918718709842) (lf 16980582645) (lf 16980582645))) (node (node (lf 42333143932939) (lf 963859940656201752) (lf 1044956073788506204) (lf 42333143932939)) (node (lf 855784546461073558) (lf 8265006119719660945432) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555702301) (lf 9298167939321234718810) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050845) (lf 1098953083654062088) (lf 17249050845) (lf 17249050845))) (node (node (lf 99516071190661) (lf 963877534855512118) (lf 99516071190661) (lf 99516071190661)) (node (lf 2105537) (lf 9150503880653881835548) (lf 2105537) (lf 2105537)) (node (lf 1925315) (lf 122605478903828) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 107759387836428) (lf 3440913) (lf 3440913))) (node (node (lf 221207) (lf 1080977171206242382) (lf 221207) (lf 221207)) (node (lf 1679437) (lf 1116991671688036404) (lf 1679437) (lf 1679437)) (node (lf 13429734148749317144652) (lf 1098969576328912934) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3457353) (lf 111055640805412) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 8117513246216660074546) (lf 2483200005)) (node (lf 1581231) (lf 9298275985030361579536) (lf 1581231) (lf 1581231)) (node (lf 16443482309) (lf 981896874993221704) (lf 16443482309) (lf 16443482309)) (node (lf 7986798647) (lf 882780298318807048) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956875) (lf 927831143905607708) (lf 9731956875) (lf 9731956875)) (node (lf 8120705077) (lf 8265069170114444247064) (lf 8120705077) (lf 8120705077)) (node (lf 139103053766813) (lf 122604673597448) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 8117459179931387346952) (lf 2056439) (lf 2056439))) (node (node (lf 12282159239) (lf 918841539252813888) (lf 12282159239) (lf 12282159239)) (node (lf 13758931077) (lf 9298239962830412316700) (lf 13758931077) (lf 13758931077)) (node (lf 15638241477) (lf 990873288258060308) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 1099005860212703244) (lf 3359007) (lf 3359007))) (node (node (lf 1564823) (lf 1117024662070427760) (lf 1564823) (lf 1564823)) (node (lf 121510062301381) (lf 9298167918430513791028) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943791) (lf 909834883244310596) (lf 16040943791) (lf 16040943791)) (node (lf 3227987) (lf 114362363183140) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208302727) (lf 819744752043212816) (lf 1044949475913433156) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 783709902878392344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101255833) (lf 1135039055815114824) (lf 15101255833) (lf 15101255833)) (node (lf 16712130805) (lf 936830095480487944) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956873) (lf 837765199141748782) (lf 9731956873) (lf 9731956873)) (node (lf 1126004372998078618) (lf 7084333436405832597532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 990866690986729480) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 945830695786921992) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959660571) (lf 1116998268757737507) (lf 3959660571) (lf 3959660571)) (node (lf 963883583311200390) (lf 9298023799943902789678) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642343) (lf 122608834625572) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 8117369114535909539860) (lf 3457327) (lf 3457327))) (node (node (lf 12953329821) (lf 9150269686876188377104) (lf 12953329821) (lf 12953329821)) (node (lf 8191291231262545068174) (lf 9150503894947532996662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175145169) (lf 945864779774967878) (lf 16175145169) (lf 16175145169)) (node (lf 3342685) (lf 127557308317732) (lf 3342685) (lf 3342685)))) (node (node (node (lf 84122371432581) (lf 1080953530431176720) (lf 8560280150977884684358) (lf 84122371432581)) (node (lf 29140480991253) (lf 819738699897421848) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855819) (lf 8265105228598277226574) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 1098953083654012936) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 864790088998453300) (lf 14161436819) (lf 14161436819)) (node (lf 16980123805) (lf 864776895194464284) (lf 16980123805) (lf 16980123805)) (node (lf 843877) (lf 14965571596) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 107756703219724) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 136352529055816) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979639883) (lf 7084387492795500675124) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033582820) (lf 134153237332004) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506497) (lf 1098992668220751892) (lf 3506497) (lf 3506497))) (node (node (lf 3691372583) (lf 8264952072126085890064) (lf 3691372583) (lf 3691372583)) (node (lf 1080978823360118928) (lf 927847081589669952) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16846315731) (lf 1098989367538212938) (lf 16846315731) (lf 16846315731)) (node (lf 3178861) (lf 8560172046994641551398) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 8560280133385698639910) (lf 286725)) (node (lf 1035927981531652258) (lf 9150404794865009737744) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63228026216531) (lf 1116998268757803072) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867109) (lf 127558315802728) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 83572548509830) (lf 783715955561054232) (lf 1044949476316086346) (lf 83572548509830)) (node (lf 7852171285) (lf 9297978751853001097240) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956933029675162) (lf 8855446074954330406990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 8560036922513145774088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29139004497941) (lf 963877534721294388) (lf 29139004497941) (lf 29139004497941)) (node (lf 1135012671697354908) (lf 9150449837458353291292) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 106994141370981130044981282) (lf 122608834625548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 127550328438796) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875818004) (lf 1008918479804039244) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 120410416455883) (lf 7600923348458071916596) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976939) (lf 882810541465698342) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 9003056024455457079316) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3506553) (lf 7453367409167124955186) (lf 1335443)) (node (lf 58827831894059) (lf 8265060158517142978576) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832787653) (lf 8265123235300205346880) (lf 14832787653) (lf 14832787653)) (node (lf 139104664461493) (lf 127550597431391) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9887797105876965343236) (lf 1116999920173121560) (lf 134154378182764) (lf 9887797105876965343236)) (node (lf 450613) (lf 981868287690866712) (lf 450613) (lf 450613)) (node (lf 12839492372788972978204) (lf 9298276029010826690656) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056863) (lf 801715507710803976) (lf 1056863) (lf 1056863))) (node (node (lf 12147925125) (lf 1116999922186387510) (lf 12147925125) (lf 12147925125)) (node (lf 680003) (lf 8265105201110486532124) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1004400583371014164) (lf 7315726437) (lf 7315726437)) (node (lf 3227925) (lf 111057922768908) (lf 3227925) (lf 3227925))) (node (node (lf 86441664369572614215221262) (lf 1008923977362178134) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458688525) (lf 8265060178308352278580) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211051) (lf 120952655151146) (lf 7584211051) (lf 7584211051)) (node (lf 3260747) (lf 7248101412) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 107215269134371) (lf 7453376426261984362564) (lf 13221666949)) (node (lf 1581201) (lf 702645109585575960) (lf 1581201) (lf 1581201)) (node (lf 12617996332616565440534) (lf 963883575726948424) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130743) (lf 990866690986311688) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 1008913529384468508) (lf 13892706443) (lf 13892706443)) (node (lf 991297) (lf 9150548914451132366872) (lf 991297) (lf 991297)) (node (lf 123709890863261) (lf 860285394489851912) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023647) (lf 8117477194329896861704) (lf 2023647) (lf 2023647))) (node (node (lf 18143619751945) (lf 981890282822516800) (lf 18143619751945) (lf 18143619751945)) (node (lf 47834058006599) (lf 8264952088618760306734) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 1099000914557960212) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 909808493555646484) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 6420151563962208682000) (lf 2214830097) (lf 2214830097)) (node (lf 120960239378628) (lf 864791188845625398) (lf 120960239378628) (lf 120960239378628)) (node (lf 1974385) (lf 945863680263340100) (lf 1974385) (lf 1974385)) (node (lf 3424599) (lf 1044943972181000228) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 878307490117713936) (lf 990899677409542212) (lf 13355901063)) (node (lf 102816619585683) (lf 7084360455804573614104) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950489) (lf 8265105227498765598796) (lf 16711950489) (lf 16711950489)) (node (lf 17249018089) (lf 9002677715489687502856) (lf 17249018089) (lf 17249018089))) (node (node (lf 936836693155233928) (lf 1008913530592428078) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1532085) (lf 7527082315773431414812) (lf 1532085) (lf 1532085)) (node (lf 1843297) (lf 105012488142856) (lf 1843297) (lf 1843297)) (node (lf 17249050873) (lf 1044909887589253128) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 1135014321366990912) (lf 10537361555) (lf 10537361555)) (node (lf 40136939708425) (lf 9150503890549486485550) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161893) (lf 115461539381284) (lf 7584161893) (lf 7584161893)) (node (lf 3309875) (lf 936856484565254164) (lf 3309875) (lf 3309875))) (node (node (lf 15100813457) (lf 7526974222785304559632) (lf 15100813457) (lf 15100813457)) (node (lf 132505178595533) (lf 8043645209526441345082) (lf 132505178595533) (lf 132505178595533)) (node (lf 7852679219) (lf 108864469827654) (lf 7852679219) (lf 7852679219)) (node (lf 3473761) (lf 115455969345572) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 990889780730806314) (lf 1106053)) (node (lf 319525) (lf 7600923328666862616592) (lf 319525) (lf 319525)) (node (lf 12470404365078690807826) (lf 8043699256020504772672) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724918087124272316468) (lf 134154378182751) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 2885787659) (lf 819744752580083736) (lf 990902975944425546) (lf 2885787659)) (node (lf 134702322573461) (lf 8264979098121896673304) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555817037) (lf 8855419057754612645974) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 891787497708011528) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836931262867980292) (lf 1080962874132160564) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1581247) (lf 1008892084880998428) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 120952655151116) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 1044926379994693644) (lf 3178765) (lf 3178765))) (node (node (lf 10805813397) (lf 1135019267223158860) (lf 10805813397) (lf 10805813397)) (node (lf 120410282221707) (lf 8855301945472603127860) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 945860936248999974) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 891803990382395428) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3416479) (lf 8560172053591711318066) (lf 872488965)) (node (lf 11142328850567594852366) (lf 8265105194513416765456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14161584277) (lf 8855446067257749012544) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 1099005867393450088) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 878300893853155356) (lf 1044950569519480914) (lf 1171471)) (node (lf 4362526745) (lf 1134990677303164952) (lf 4362526745) (lf 4362526745)) (node (lf 139103322218715) (lf 666607515869544456) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 936856483759947784) (lf 909407) (lf 909407))) (node (node (lf 1677910023) (lf 927843788759089210) (lf 1677910023) (lf 1677910023)) (node (lf 1728707) (lf 8265123215508996046876) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1004411578487455764) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 13959528460) (lf 3408153) (lf 3408153))) (node (node (lf 1564833) (lf 1080983768276009050) (lf 1564833) (lf 1564833)) (node (lf 59928551661581) (lf 9150512901047276126260) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 1004410480989077554) (lf 7449927727) (lf 7449927727)) (node (lf 3359055) (lf 945853783786012708) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 684626310546522128) (lf 9002902928456405270596) (lf 2617319431)) (node (lf 131954281660560) (lf 8264843990133075312664) (lf 131954281660560) (lf 131954281660560)) (node (lf 16577650887) (lf 1135024762163740744) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 666607514057605128) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 1134996726765027356) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439015923739) (lf 8855446045267516456984) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353181) (lf 891817738707189768) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 945870280084570120) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893321) (lf 1008911880586788928) (lf 10268893321) (lf 10268893321)) (node (lf 56630687883271) (lf 7084387489496965791790) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257831) (lf 14965620772) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 1044916484390027284) (lf 3424553) (lf 3424553))) (node (node (lf 4362346521) (lf 684626313029550096) (lf 4362346521) (lf 4362346521)) (node (lf 114912858300615) (lf 8855301946572114755638) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657395039200723048) (lf 1044957722250641476) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3391835) (lf 945866977925742628) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1140924423) (lf 927831143100301328) (lf 936859786455629894) (lf 1140924423)) (node (lf 8929043885775664726162) (lf 7896017195049270280216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 67626072694859) (lf 9298140910026889052236) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 882780298319003656) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570224147) (lf 1135002774548742190) (lf 5570224147) (lf 5570224147)) (node (lf 2072763) (lf 8264952078723155656732) (lf 2072763) (lf 2072763)) (node (lf 12987084341976450695200) (lf 1098983321566609416) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 882786895388639244) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627475) (lf 117660831105096) (lf 12550627475) (lf 12550627475)) (node (lf 12101532526851584983048) (lf 9150593962542034059310) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7584161865) (lf 120952655151140) (lf 7584161865) (lf 7584161865)) (node (lf 3506491) (lf 8560181044298291658772) (lf 3506491) (lf 3506491))) (node (node (lf 319523) (lf 7084333429808762830864) (lf 319523) (lf 319523)) (node (lf 132505178595473) (lf 1008908577555415098) (lf 132505178595473) (lf 132505178595473)) (node (lf 7718199347) (lf 1099000917913403462) (lf 7718199347) (lf 7718199347)) (node (lf 3162467) (lf 1098999263142838308) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1044942872669356074) (lf 1597573)) (node (lf 860199) (lf 8855301925681393827856) (lf 860199) (lf 860199)) (node (lf 14430134419) (lf 9298077853035035983936) (lf 14430134419) (lf 14430134419)) (node (lf 16712114419) (lf 1044957723190165586) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624369291) (lf 918823944382414872) (lf 990907380701823058) (lf 13624369291)) (node (lf 100617327796375) (lf 7600923333064909127704) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 9298167937122211463254) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599029) (lf 990866690986557448) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537312403) (lf 864791194952532022) (lf 10537312403) (lf 10537312403)) (node (lf 1581121) (lf 8043699236229295472668) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 14966161420) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 114362363183116) (lf 3326221) (lf 3326221))) (node (node (lf 270359) (lf 981897981551394894) (lf 270359) (lf 270359)) (node (lf 8634004080183119200394) (lf 981883680853655604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930661) (lf 1044940128051331110) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375433) (lf 91266713174052) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 8117477217419641045042) (lf 1409392645)) (node (lf 16040452239) (lf 8855446040869469945872) (lf 16040452239) (lf 16040452239)) (node (lf 2007237) (lf 9298239982621621616704) (lf 2007237) (lf 2007237)) (node (lf 8121147447) (lf 74769206706184) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 107212853280796) (lf 5301739535) (lf 5301739535)) (node (lf 8120623129) (lf 9150503878454858579992) (lf 8120623129) (lf 8120623129)) (node (lf 14832853149) (lf 74771018842120) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 9002893888271801679880) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 105557948653632) (lf 5838921751) (lf 5838921751)) (node (lf 11953940559313576148996) (lf 8855446047466539712540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 122609506353172) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 1044956066809085964) (lf 3473693) (lf 3473693))) (node (node (lf 1564827) (lf 1080987068958376032) (lf 1564827) (lf 1564827)) (node (lf 114912724082885) (lf 9150566944242804670516) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194319) (lf 1044957721042681906) (lf 16175194319) (lf 16175194319)) (node (lf 3539279) (lf 1098976173398310948) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79187223900077411688054791) (lf 878287698908119056) (lf 909834884116725828) (lf 79187223900077411688054791)) (node (lf 63225878454323) (lf 6641611576436974796824) (lf 63225878454323) (lf 63225878454323)) (node (lf 2040023) (lf 1117015860944044104) (lf 2040023) (lf 2040023)) (node (lf 8121131113) (lf 7231790284410349322248) (lf 8121131113) (lf 8121131113))) (node (node (lf 1224996691971784716) (lf 810743594935025710) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16845856947) (lf 9298239960631389061144) (lf 16845856947) (lf 16845856947)) (node (lf 794719) (lf 945860934235734024) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 1098992667415445512) (lf 8658067553) (lf 8658067553))) (node (node (lf 720660063086346376) (lf 1080969474624847936) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 107758515421220) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 114359141744660) (lf 3309867) (lf 3309867))) (node (node (lf 6510092321) (lf 8043465042451602014224) (lf 6510092321) (lf 6510092321)) (node (lf 131405666967695) (lf 1008906378532159542) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194321) (lf 1099000917779185732) (lf 16175194321) (lf 16175194321)) (node (lf 3178845) (lf 1098989367538040868) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4899086345) (lf 981891930814890000) (lf 1044949476047650886) (lf 4899086345)) (node (lf 3557187621) (lf 9150395792063801491480) (lf 3557187621) (lf 3557187621)) (node (lf 121510733439179) (lf 9150666036628746534988) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 990866690986508296) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 878304193998700596) (lf 12013723795) (lf 12013723795)) (node (lf 16980123829) (lf 819740898920677404) (lf 16980123829) (lf 16980123829)) (node (lf 17248821457) (lf 122605478772748) (lf 17248821457) (lf 17248821457)) (node (lf 17248821441) (lf 91262015537164) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698373275) (lf 123158389325896) (lf 14698373275) (lf 14698373275)) (node (lf 50033081294923) (lf 7084369478396991160372) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803301) (lf 12818677796) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 990906277163663380) (lf 3408193) (lf 3408193))) (node (node (lf 1466531) (lf 7600869285471334072336) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 9150566947541339553850) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443662515) (lf 1044957722653294666) (lf 16443662515) (lf 16443662515)) (node (lf 3309923) (lf 1044926379994726438) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 127557308317738) (lf 1597575)) (node (lf 7046733833) (lf 1080943082922901520) (lf 7046733833) (lf 7046733833)) (node (lf 1810643) (lf 9298086860234290741312) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 1044956066809110620) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944059559941) (lf 963877532842246168) (lf 120960238583900) (lf 15944059559941)) (node (lf 1107989974220161190) (lf 8855301930079440338968) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725987057693) (lf 9298239996915272777818) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549853) (lf 7231925392399170682888) (lf 16980549853) (lf 16980549853))) (node (node (lf 10268876933) (lf 1008906383028650038) (lf 10268876933) (lf 10268876933)) (node (lf 1597507) (lf 9298077833243826683932) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 860278798225293332) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 1044943972181000204) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 1117005970372755534) (lf 221199) (lf 221199)) (node (lf 51132458688581) (lf 1135006070465953844) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408012) (lf 1099000915765919782) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3490121) (lf 13958987812) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 8560280139982768406578) (lf 4630683653)) (node (lf 1433745) (lf 6420169582758764707864) (lf 1433745) (lf 1433745)) (node (lf 14832672917) (lf 1008918473160097864) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 891787497707765768) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 927848736091652124) (lf 9731956871) (lf 9731956871)) (node (lf 434201) (lf 9150512885654113337368) (lf 434201) (lf 434201)) (node (lf 15101305037) (lf 860278797419986952) (lf 15101305037) (lf 15101305037)) (node (lf 2056431) (lf 8560181037701221892104) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 927847087293972544) (lf 14429905047) (lf 14429905047)) (node (lf 125907840311429) (lf 9298275991627431346204) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 1044916484390510612) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 134148204101644) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 1135039058432458864) (lf 1826967) (lf 1826967)) (node (lf 990906280989769924) (lf 9150666023434607001652) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911055) (lf 1004413780731969604) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 1044942872669356068) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 837759150552727568) (lf 114362363510852) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 7527055291976643887128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711868569) (lf 1135043453861691464) (lf 16711868569) (lf 16711868569)) (node (lf 16712130793) (lf 7748299118475156291592) (lf 16712130793) (lf 16712130793))) (node (node (lf 14026940559) (lf 864786796906020910) (lf 14026940559) (lf 14026940559)) (node (lf 12953542837) (lf 7527055294175667142684) (lf 12953542837) (lf 12953542837)) (node (lf 1843423) (lf 990896930509520904) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 9002956938666584981512) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107144219) (lf 1116998271643877440) (lf 6107144219) (lf 6107144219)) (node (lf 1035941177349128326) (lf 1008901980485648430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243913) (lf 111063492804644) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506479) (lf 8560090972305744085012) (lf 3506479) (lf 3506479))) (node (node (lf 15100813469) (lf 9297843639466133225488) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092566125297806) (lf 9150512902146787754038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248952529) (lf 1004418178912763974) (lf 17248952529) (lf 17248952529)) (node (lf 3318163) (lf 13959528484) (lf 3318163) (lf 3318163)))) (node (node (node (lf 684626317392527492) (lf 1116999919636250640) (lf 990900776921169990) (lf 684626317392527492)) (node (lf 64324987412517) (lf 7527091320773662916632) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410684874907) (lf 8855401038958056620110) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 747672307753074696) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 878307492533633076) (lf 1220629) (lf 1220629)) (node (lf 1482909) (lf 7527136358968959959068) (lf 1482909) (lf 1482909)) (node (lf 876645) (lf 105014500835340) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 111055640756236) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 138551552344136) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385855918146) (lf 8855274923874838855732) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136355080093924) (lf 134148203995172) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522881) (lf 8117513229723985657876) (lf 3522881) (lf 3522881))) (node (node (lf 56628003266567) (lf 8855247882485865283600) (lf 56628003266567) (lf 56628003266567)) (node (lf 8855446076609906966672) (lf 963875879145504832) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16846315699) (lf 115462680338514) (lf 16846315699) (lf 16846315699)) (node (lf 3244397) (lf 945870282097836070) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 1044926380263669798) (lf 90119)) (node (lf 1035923583015338118) (lf 7084387473004291375120) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618214931) (lf 1135012667535720512) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867061) (lf 13960208492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83572548509828) (lf 878297595049787416) (lf 114362766164042) (lf 83572548509828)) (node (lf 64324987297813) (lf 7084387477402337886232) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029609626) (lf 9150593980134220103758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 747672312182259720) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 981891933230809140) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 532543) (lf 9298023790048298139676) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 122609103093772) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 7248052236) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875817996) (lf 1080976071694614604) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129206509478091) (lf 7896071253637961613364) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742795) (lf 882796792805621798) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 91262283989028) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 3187075) (lf 936856486578520114) (lf 1597587)) (node (lf 10994736874783047434250) (lf 9150503874056812068880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443482323) (lf 8855419045659984740416) (lf 16443482323) (lf 16443482323)) (node (lf 16980549813) (lf 127558314983528) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887797112474236461066) (lf 1134996726496591896) (lf 8560280157574954451026) (lf 9887797112474236461066)) (node (lf 3691421721) (lf 1008889885857742872) (lf 3691421721) (lf 3691421721)) (node (lf 12839492374438441746460) (lf 9298276037806919712880) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1007727) (lf 9002812823478508863496) (lf 1007727) (lf 1007727))) (node (node (lf 6641530511650192507012) (lf 1135007172595253302) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1614019) (lf 8855401011470265925660) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 882786897200971796) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 115462680231948) (lf 3277077) (lf 3277077))) (node (node (lf 1319067) (lf 1117010368419266646) (lf 1319067) (lf 1319067)) (node (lf 59928551710733) (lf 8855355988668131672116) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 127556167467050) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 882803388063301668) (lf 3293515) (lf 3293515)))) (node (node (node (lf 107762072748165) (lf 13086818339) (lf 936857587298123844) (lf 107762072748165)) (node (lf 1974465) (lf 7526974227183351070744) (lf 1974465) (lf 1974465)) (node (lf 12618104422856248672278) (lf 1008919572671742024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 1044909887320064008) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 1080953531236483100) (lf 11745222791) (lf 11745222791)) (node (lf 8120705049) (lf 9298122867041077215256) (lf 8120705049) (lf 8120705049)) (node (lf 139103322218653) (lf 1004400582565707784) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 8560199052099731406856) (lf 2023615) (lf 2023615))) (node (node (lf 1677893641) (lf 981890277923381312) (lf 1677893641) (lf 1677893641)) (node (lf 56630151028807) (lf 9150395804158429397038) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040927463) (lf 105014500835364) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 114359141695508) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 6641512492847125954576) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 7527136373262611120182) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 990899676537126980) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473751) (lf 108858899480612) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13356032135) (lf 107212047974416) (lf 1044942872938086468) (lf 13356032135)) (node (lf 133603213631667) (lf 810731500642664472) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354475983000) (lf 8855401037858544992332) (lf 136354475983000) (lf 136354475983000)) (node (lf 1153058410315284712) (lf 747672307484622856) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1204243) (lf 1080959579020197934) (lf 1204243) (lf 1204243)) (node (lf 12550840477) (lf 7600869292068403839004) (lf 12550840477) (lf 12550840477)) (node (lf 1585337444088922204) (lf 74774039224328) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050865) (lf 9003056017858387312648) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 112161125400648) (lf 10537361547) (lf 10537361547)) (node (lf 57729259986953) (lf 8265069182209072152622) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258185) (lf 115455096930340) (lf 7047258185) (lf 7047258185)) (node (lf 3359035) (lf 8560172037099036901396) (lf 3359035) (lf 3359035))) (node (node (lf 15101075617) (lf 8264843985735028801552) (lf 15101075617) (lf 15101075617)) (node (lf 114912858316945) (lf 8265006138411358617658) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986896979) (lf 108858899685446) (lf 7986896979) (lf 7986896979)) (node (lf 3490145) (lf 1098993765584617508) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1098976173398310954) (lf 1138821)) (node (lf 2617548809) (lf 7896071233846752313360) (lf 2617548809) (lf 2617548809)) (node (lf 12470512451469747699730) (lf 8265060184905422045248) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936101522781798452) (lf 134155385569396) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5033271307) (lf 878301993096364056) (lf 1044946171472969802) (lf 5033271307)) (node (lf 16443154581) (lf 8855274908481676066840) (lf 16443154581) (lf 16443154581)) (node (lf 68725987057755) (lf 9150566962934502342742) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 909801896485928968) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182836931263069331460) (lf 1080971125033140276) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564859) (lf 1080949679992668188) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 127556167467020) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 1098976173398310924) (lf 3244301) (lf 3244301))) (node (node (lf 14832378013) (lf 1135019269370642508) (lf 14832378013) (lf 14832378013)) (node (lf 129207314800843) (lf 9150449850652492824628) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 945847187588923430) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 114360349671460) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 9002893911361545863218) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 8855401004873196158992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810629) (lf 9150593972437638709312) (lf 1810629) (lf 1810629)) (node (lf 8121147507) (lf 134148204101727) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973579) (lf 819744752848519196) (lf 9003056058540317540434) (lf 1140973579)) (node (lf 8120705079) (lf 8043699234030272217112) (lf 8120705079) (lf 8120705079)) (node (lf 123709890977949) (lf 860268901815189512) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 8117450172732132589576) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691192343) (lf 981891933633462330) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 8855419025868775440412) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 909808494965243924) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 134154378182668) (lf 3424537) (lf 3424537))) (node (node (lf 1826977) (lf 1117012567442522202) (lf 1826977) (lf 1826977)) (node (lf 59929625468941) (lf 8043744285419708792884) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 122609506598962) (lf 7449731119) (lf 7449731119)) (node (lf 3440975) (lf 990889780730806308) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764803079) (lf 684626312694005776) (lf 936859786321412164) (lf 4764803079)) (node (lf 1466419) (lf 8855139800492854706200) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 1008926169741606984) (lf 14430036119) (lf 14430036119)) (node (lf 16577650871) (lf 6124985639985762959368) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 1135014318951071772) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909018) (lf 9150593950447406153752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053652125) (lf 1004411577682149384) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105473) (lf 990906276358357000) (lf 2105473) (lf 2105473))) (node (node (lf 10805780629) (lf 1008911876090257472) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821735768226848834) (lf 864786790799114286) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 105015306240036) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 81371108507668) (lf 3162411) (lf 3162411))) (node (node (lf 6509830169) (lf 7526956208386795044880) (lf 6509830169) (lf 6509830169)) (node (lf 131405666967755) (lf 9150449851752004452406) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657395039200706664) (lf 107759388057668) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3440987) (lf 990902974870536228) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1140924421) (lf 927848735286345744) (lf 8117477228414757322822) (lf 1140924421)) (node (lf 8929061900174174208146) (lf 8043591147639215128600) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961290) (lf 8855446073854818779212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615675) (lf 891787497707962376) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570256915) (lf 1135014320159031342) (lf 5570256915) (lf 5570256915)) (node (lf 16980074653) (lf 8855247889082935050268) (lf 16980074653) (lf 16980074653)) (node (lf 1585337444088922144) (lf 1098953083654496264) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018049) (lf 114359141564428) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 119859854393416) (lf 14698111123) (lf 14698111123)) (node (lf 1477237857281687560) (lf 9150666020136072118318) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8121032777) (lf 122610311200804) (lf 8121032777) (lf 8121032777)) (node (lf 3522875) (lf 8560199058696801173524) (lf 3522875) (lf 3522875))) (node (node (lf 352291) (lf 9150368766067990708240) (lf 352291) (lf 352291)) (node (lf 132506252353741) (lf 1080966172667084858) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577896691) (lf 122609506795594) (lf 16577896691) (lf 16577896691)) (node (lf 3195235) (lf 127550597431332) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1044943972181000234) (lf 1138823)) (node (lf 7046750217) (lf 9150449830861283524624) (lf 7046750217) (lf 7046750217)) (node (lf 16309248211) (lf 8265069192104676802624) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 115455969452114) (lf 16980549875) (lf 16980549875))) (node (node (lf 111061010333835) (lf 918841536568459288) (lf 115462680445010) (lf 111061010333835)) (node (lf 135801968418983) (lf 7896071238244798824472) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 8855446081551400173658) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599005) (lf 1044909887320309768) (lf 16980599005) (lf 16980599005))) (node (node (lf 99516339658901) (lf 878307492667850806) (lf 99516339658901) (lf 99516339658901)) (node (lf 1441222253865320480) (lf 8265060165114212745244) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892515) (lf 134148203995148) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 990899676335603724) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 1008919577168183374) (lf 270351) (lf 270351)) (node (lf 8634058123378647646346) (lf 1008905279020531764) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 105014501408806) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408201) (lf 1098969576328445988) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 990906279176929330) (lf 2483134469)) (node (lf 131403384938639) (lf 9150593946049359642640) (lf 131403384938639) (lf 131403384938639)) (node (lf 1613973) (lf 9298276011418640646208) (lf 1613973) (lf 1613973)) (node (lf 7986896983) (lf 747672307484426248) (lf 7986896983) (lf 7986896983))) (node (node (lf 3154239495) (lf 918823944650850332) (lf 3154239495) (lf 3154239495)) (node (lf 532533) (lf 9298077831044803428376) (lf 532533) (lf 532533)) (node (lf 139103053766861) (lf 105012487553032) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105567) (lf 7453376393276635529224) (lf 2105567) (lf 2105567))) (node (node (lf 12282175639) (lf 107215269199936) (lf 12282175639) (lf 12282175639)) (node (lf 11953940561512599404548) (lf 9150593952646429409308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 945837291984273428) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 120953527566348) (lf 3490077) (lf 3490077))) (node (node (lf 1826971) (lf 1117015865977405536) (lf 1826971) (lf 1826971)) (node (lf 121510062301387) (lf 8855446060660679245876) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194287) (lf 1099000916571226162) (lf 16175194287) (lf 16175194287)) (node (lf 3162451) (lf 891820483057057828) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597689991) (lf 810737552788455440) (lf 945870284111102020) (lf 9597689991)) (node (lf 63225610002451) (lf 6862972505321892069400) (lf 63225610002451) (lf 63225610002451)) (node (lf 1761433) (lf 1135030259721961544) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259515496) (lf 7305577260705321746440) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224996691971784712) (lf 878300895061114926) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16845856923) (lf 9298275989428408090648) (lf 16845856923) (lf 16845856923)) (node (lf 778331) (lf 945830694914506760) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 8117513223126915891208) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 1080969471201927232) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 8855301942174068244526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 122608700391460) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 7231925398996240449556) (lf 3326251) (lf 3326251))) (node (node (lf 10805813401) (lf 8264825971336519286800) (lf 10805813401) (lf 10805813401)) (node (lf 113813078204559) (lf 1116992771199664182) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419314385) (lf 1004413780866187334) (lf 141303419314385) (lf 141303419314385)) (node (lf 3244381) (lf 115462680231972) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4899151881) (lf 1008895936393117712) (lf 114362497728582) (lf 4899151881)) (node (lf 3557187605) (lf 9297969744653746339864) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139083) (lf 9298276018015710412876) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 1044909887320260616) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 864790088797028387) (lf 12013756563) (lf 12013756563)) (node (lf 1581213) (lf 9150404801462079504412) (lf 1581213) (lf 1581213)) (node (lf 15101206689) (lf 12818087948) (lf 15101206689) (lf 15101206689)) (node (lf 9482761497348356702400) (lf 2818867212) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8043618171440365453450) (lf 131948912115747) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979623499) (lf 7527091336166825705524) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465828) (lf 7248535588) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440961) (lf 1044949472692207636) (lf 3440961) (lf 3440961))) (node (node (lf 10773348927598900822020) (lf 7896017190651223769104) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1080987069898670284) (lf 9150593969139103825978) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16577880275) (lf 111057922941002) (lf 16577880275) (lf 16577880275)) (node (lf 3342691) (lf 7231925408891845099558) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 134154378182698) (lf 1204363)) (node (lf 860169) (lf 1116971880478736400) (lf 860169) (lf 860169)) (node (lf 1728709) (lf 8265105220901695832128) (lf 1728709) (lf 1728709)) (node (lf 16712114405) (lf 1044957723861254236) (lf 16712114405) (lf 16712114405))) (node (node (lf 42333143965709) (lf 981891931351760920) (lf 1098999269317050460) (lf 42333143965709)) (node (lf 1107989974220161174) (lf 9150449835259330035736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718491165) (lf 9298276025712291807322) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975708) (lf 7305712368694143107080) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12147957909) (lf 1008913531129298998) (lf 12147957909) (lf 12147957909)) (node (lf 565315) (lf 8265069172313467502620) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 747678908379611156) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 114362765885452) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 1135020366734786638) (lf 188431) (lf 188431)) (node (lf 59928551710789) (lf 7600977391653600460852) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 107758515421226) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3539273) (lf 115454224187428) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 9003001997752602951730) (lf 4630814725)) (node (lf 1974447) (lf 6641530511643681980440) (lf 1974447) (lf 1974447)) (node (lf 16443285653) (lf 1080976068271767624) (lf 16443285653) (lf 16443285653)) (node (lf 16712130803) (lf 909801896485683208) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745239183) (lf 963877533110681628) (lf 11745239183) (lf 11745239183)) (node (lf 991285) (lf 9298086838244058185752) (lf 991285) (lf 991285)) (node (lf 16980386013) (lf 1004393985495842824) (lf 16980386013) (lf 16980386013)) (node (lf 2056415) (lf 891787500258377736) (lf 2056415) (lf 2056415))) (node (node (lf 7896026202252887867526) (lf 927848738507571264) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15369543813) (lf 6715425586424339398702) (lf 15369543813) (lf 15369543813)) (node (lf 134155989721284) (lf 1044957719029415956) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490079) (lf 747678904554389524) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 1135039060579942512) (lf 1564815) (lf 1564815)) (node (lf 114362968260804) (lf 9298239976024551850036) (lf 114362968260804) (lf 114362968260804)) (node (lf 16040911023) (lf 114362363183167) (lf 16040911023) (lf 16040911023)) (node (lf 3293523) (lf 107759387836452) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208351879) (lf 864770297587589136) (lf 1098992671441977412) (lf 11208351879)) (node (lf 102816619602099) (lf 8264925054926368129048) (lf 102816619602099) (lf 102816619602099)) (node (lf 2040033) (lf 7896134317226884448332) (lf 2040033) (lf 2040033)) (node (lf 141303956283625) (lf 8117233999950018412552) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805715081) (lf 878307492130979886) (lf 10805715081) (lf 10805715081)) (node (lf 1581243) (lf 9150368772665060474908) (lf 1581243) (lf 1581243)) (node (lf 1827035) (lf 990866691188293640) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 8560280116893024223240) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107127827) (lf 1116999922857476160) (lf 6107127827) (lf 6107127827)) (node (lf 1035945575395639430) (lf 1116988373153153070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161895) (lf 111057050353700) (lf 7584161895) (lf 7584161895)) (node (lf 3162419) (lf 801722104780570644) (lf 3162419) (lf 3162419))) (node (node (lf 10805780625) (lf 6641530507245635469328) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092566125265038) (lf 9150593966940080570422) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 990900776048754758) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3375457) (lf 134154378182692) (lf 3375457) (lf 3375457)))) (node (node (node (lf 684626317392527492) (lf 1134996725959720976) (lf 1044943972449714246) (lf 684626317392527492)) (node (lf 64324987412501) (lf 8264961083723387158552) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 9298122896727891165262) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 6567788562548890320904) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496403) (lf 107214463893556) (lf 15944596496403) (lf 15944596496403)) (node (lf 2072757) (lf 8043645193033766928412) (lf 2072757) (lf 2072757)) (node (lf 942181) (lf 122607492284428) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 13958938636) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 927853684363739212) (lf 51129237020685) (lf 51129237020685)) (node (lf 99739700883462732043010058) (lf 9150422829054728552500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880550) (lf 134155384815652) (lf 136355549880550) (lf 136355549880550)) (node (lf 3547567) (lf 8560235087493820203028) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 9150395787665754980368) (lf 100617059360903) (lf 100617059360903)) (node (lf 1080987069898670224) (lf 981890277923422272) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16309182643) (lf 122609641062482) (lf 16309182643) (lf 16309182643)) (node (lf 3260781) (lf 1044949473900167206) (lf 3260781) (lf 3260781)))))))
set_option maxRecDepth 524288 in
private def p28400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69639f81a48e631cf40d2470b8e820692384c73b0349015638480548e0b1c2c02a400b8e0a002a380c70100151bfe37f800a8df31be400544ed8392135427687e1105a1cc40ad8185105619bc34887df10721d9c13f82cea33b0f341e242cf86120b3a168c30905a111c626b8470888f1364223444589b21112224c4d908910f2e26d83ca86ff0c8c1bf438386460e0a1bec32306f91046192841089d7135427544e789aa139a274c4d509d146060ea9180810f137c043515783e6455a8cdc1d3227944be2ff912ea1e30c7c87850ff8a6243fa88cc309223144561939114a243137c89050c18976430211cc31304710f8627183e086830c9c1a0448189be12021ccc32b07310e4e195839287230cac1c843db89c60f6a1ecc4e307b10f7e27183de853b0c4414e42a186220a82151c31105450b6e18782da841307cc104420583e60812105c1f3041509a60fa826884db07d4136441b865a106a101c1f304050d7e194835e88a31384228429b86220a6a14fc311053d09c60fa827084d707d4135426f83ea09ba1aec32906b90d66194835886b70ca41ad439586560e521cbc32b072d42ee2da90ba8913137c244448589be1212241c4df0905121e26f8486a16b0cac85a44f989ba13e21b0c32906c1444e0fa9112a1eb0c4487a51998fc61cbe410872ea32f00f419a5195a28e0cd28c9c0eb22b94646289862a8e9b20843a647c98fd21f228c6d18d0c19463e3068335231b1e1c40c518b81d245728c4c7291031461e2aa854d0ccd08de366823703810d86033855706c1031e0fa867d0cee09c2061c0c7018600a219ac31f0669461628a801d040d460e1888645026e0a7a8c0c4d50dc613aa53dd181058629ea8c0ca9105622f128bfc1c722fb056c0c2517b82e602ec0e047398efe1ce28bcc1d522c913be26a84eea2ef15342be51758b6616c42915173862204dc14d51718fc6207e410881ea2df0b2415982c514f145b6020807ca2d71acc35d869ea2bb0c7c01e810b228e0cd28add15d22b545a65558071143d459e16188a4a2cb135437184eb22c7446c18b5161834e06c40aa515f8b12023428282270fee1d5e3b88756a2bb0b0c1588bcea2b72a0c1558a9ea2b3006403e515780b608228aac5550aa21b3212dc1f104b5454e0eb8154a22f1b9c88b4a7b94f60aac5484f37808205440414f2583e615341024f1b816608ba78bc6d10c0e1a422dfd153045116ee2df85bb0a4508a60f7808d04513c4e7898f1b1e2e0e7c79b4f1b9e263c941ce8f1a9e4b0e8c7894f21872e0e641e783c49e273c9479083a91e25454e869870ca29b1b4c34850d18646162c868914ca2a30e941d09064a29f00e419b514d83de024411443378a5e0cda37dc3ad0a5e162418f81ef011a00e437d47878fba1e1a872c0eb00760a1c87690e502151ca63ee8728a29717642e986cca2930b243065111863e0eac0bf90f12222451e3c4872b8ee21caa8a2c3a9075639228a1c5110a261a12843c557210d450637a83f109f144fe2d5830b016608b289ec4d50dbe13b289dc5310b1207bc04690ff044e434c3a15139a17a1b9436651378652138c2708360a26b0244113475f904e1d7a899c1df01cb0304072506ba26614d4298906aa2673efc2968fc0a26344c482e8533214944c6296852f20bd44be07d841aa25b00cc199475990721d620dfc1ad037e0392895c7e1224b20b439850d98b9a43643d650bd8cf219dc291420783e6081a843c1f32179413e796905d224a413a796d08707420e7c7965087a10e0eb478f5129833a0352893c15d08e544961d3839f1e29448e2d585cc87bb138c06583dca24319fc20b8484a23f3ab476983ad1c81447688e905d07563cb288ec3a9075e3c52794cf29213a0eb482c511b8ef61f9e3f487e6a23319d40b182cea22f16c43665115808a0d02889c5ff01f609b2881c5052206167a888c27f01d20432887c2c305622f1a886c7810669442e373869ea2131d3c3a251078d1a0ebc2cf51058f161e02881c7fb104e1fb2880c68d0c1d43fe0f5803703ed43f62c3859aa1f70c7c19b50f98b12166a87bc59f0ffb1e0c3a7c81d0ff91c0e38188170c1d1bee114874f0df61e0419b50f58c9e04f414f50f38ada166a3d0c7a1104e1e02878c533007a0cda877c0eb021943b629a828703ed43ae0e481a509d61cec41c87dea1d30c942f180eb0821439e08690e58e8e1c9e40287268cbf1e84413870c8cb3196432f86cc810f19ec2424085810e003404245a18aee167632e86650d9913f62d084fd0b39438e2c383a30b3d0f762e083dca1c3138c2e083e0a1bf04dc0aa50dd89c60f723c8c7dd0f21436e35785cd106e436641c8806a1af209c3d0478b8df61e2a86ac5890b0e3e6a869c8270e9d1ef638187bc8ff3150c1a946fd8dfa1fe23b1c7030ec51e3637e878ca1a30e043838754a19f167c866c7a1104e1fea865c6d30b991e9e2ed857a8e0f1c1c3d350c99df614ec78247618ec21d4640e8750a18f0364862c7e50e3b203c38e50c3827604e401450c18cf605ac24250bf8166035a85ec067041142ee26f83e5070a0f7285cc767107220a218bc307062d42de15b82bf054a2f3a85ac16702d60e5a859c6b70d6a0ca419583e084cf07cc2898267041538ce8598e33005a00c47754e33a166393401b8e32a16700bc01a803b1c69) (ReplayFast.packedGroup 6 0x46ee1708bbd17821b4c8dd91d1177247dc5c781d523ff0c5c8fec77b0fce13ba8fdc389012d47de17b91baa3cb0e141ee51d1898a47948e851bb904e2ef45e086d315e246ec5dc849d039213ac8b287df0fca2e3c3ac880d048a08ec4ff8b470b56448c108882ca38f0fc44ff81c500ea471a8ddcaf1177a0b845e086d323762e3c8fc877b0ef21e744068b9b0ada448c2e68b470d4e16a45d683e307ba0dcc1c28bb502ba125c23951bba3762f028b1c4bd09f120261c285cf82ea1a0c24342e1904e0b848fb8bbd173615b417c8b8f038e1b848fc877b0ee61de438f8767101a172489185cd168e1a9c1768b7f02b60b4489d823d23b227fa2e4c5cf0d461722170cbbd173615b45d48bc10da6165c2e788111012204c3f388170efa47ec578916317721264275869303aa19bc5c782e116fd458e5d48b9b177a15b45e085970da6173c404881710261df48fd8af103ba1b4c17582f716fe2e3c33791f10d26074424589ff22c613e28fdcbbd1782165c369849f0d2619bc5bf91f905be2e3a8fcc1c723e147b68fb81c9093647b28fbc30315e147c63708316a3cb077427c83f107de0f8c5cd89ff177a2eb403a81d10dc2478e05a91c5862e035c85dc71f0ef5209e41383032175469627084132181458e37083eb17362eb48e285a91022204c3d9877d062e065c0e683cb14ea0d1422d8bb0a177209c57891a5177207248f1848b093612445d48bb523ca27fc8f88b9b00ea458c06b80ad016a42ea8b1c1c90e3a1de48b191f58dc60c5a8f8c9ff0cf62ee40e48bbd173601d42b691f507fe47c28fac6df070a121c0d984ef0fc61f943cc880d06de17341a185a307c147ce1e48373078547c61e28fdb067216028f7c6f90e46042a8f6d16522c547ae05a83c8a3d302d48e9d1d301ad479e38e80d6a3cb2bc48d28bb90392209c5cd91e30916126c2488ba9176a19ec8f283c5086a1a7a8f2c3f307ce2ef45d6856d0dbe16a48e785cca3c746945dc882722f2458a8f0c5390af9477e40685cca3bb061c89584eaa34b11848d251db8b520d141e54735838a130c2568ba9176a027c0ae81870e6a1c745cd91d980ea03628e4c77d102546964138a750586458e17c8b8e8e5b449439648279782209c8b1848b23922ee42478bb502d6469453a91d783ae04640c951d581b2474e38e87e509dd474617b8b8ea39f46fc27751c9904e11848d9ca75234b0bdc8d25163a39246cc8b18b8ea0db0dd41a2906ca2c72f0436b8461177207548b184eaa39b0d141b751cba28202028e4ca75236646928dac4c1032546ce17b882797822bc441391b5104e2bc45e091bd171e1b5c0e391b3062d471e06b80d9016a027c5d683e3175147161fa83eb177a2eb48e1c56d0b5217328e0c4eb237f1f9c40851bd97822bc48ddcb9b048a27fc0e280750476091c5a38bbd01661b4c2b6912322df447406b482795e22e6c5e08a75038601dc8dd916f0916127424f8bb91752079c27c83e3104e114c1f78bad13fe2ec45de80b50b520d1406b83cb0f5a1c5a8ddca75234b0b0c5c7516f94ea2bc48d28bb9038645ba8d2cb9b234a46e61228084a34b29d403b91a4a36f038404251b5893a11845dc51b38ef61f9c23084eb177146c62b69122a35f1dfc11f8b46a35b16bc11751578a9a455a8d5c0d7223a17328d4c7bd0f09469e1d08fbaa34b39d42788e72a34704348d0c0090151467e275918f8d2645ee40b87e0a2df091411d824713fe2d1c5de80710166457e8cd90c501ad456e3c3873a8eaf1d5c39e51518fde1f7a8a7c7090fbd450602b8059038144d6005873aa17742ec5d650c7a18e466a896c1a50fe5449e06a85cb223b1c8440951178b6a0f7a888c533231d44362da85dea20f02d406b51018daa127427550ed82623c6a875c80d0b951dbe3b787eaa1cb03ec2ff826ea1a31a442968692a17f14cc8864237862608da794c1ef22bd3c861958f209e37135487548438a5a4402420c52d220d20fe88e8f28907b137c8bd483b874e454241cc3ad229d19e633c9116906f0244868482d86163c6a415d16f22b5209e26e9140904307ac8724337863e0cda40ec31f2259203e01e91108ff3162c89a47e989ae449a3eec3210ff11f4e01d90ec845b0c2c116422783de089a3bfc1d1217d0d3e190834e86ab0c841aa422f861608ba1c0c323070107de0f581f684bb07c412e4333863e0cca207c325081d0d46190835086a70c841a9435786420d5a205c32508151036192840c88e7135c23943c989b60f22237c4d708dd1c2e3bf870a8efb1dfc3be476f8efe1dba390c77f0e4106963f481a48e6f1fa439b47b38fd21eca3cec7e90fa51c7e3f4871e8ee31fa43ce474b8ee21d2a38ac7710e29002e3ee800a8e271f7438947bf8fba1efa382c80f0e092036407880c8f63203c3d8479b901e1e6a3adc80f0eb51f1641087c48f3320843cc4817905a20aa3e6c82d0f991eae41687aa8ed320b43b447ef90721fba384c8390e111f2e41c87ca8f8720e43e147ad90721eb23b3c8390ecd201640288168fb320143ec47d7903a1f5a3d1c81d0f451c3e40e870e8e7f209c39f46f9904e1be23dbc8270f6d1abe41f86ae8fef210c35747f590761aba3f9c8410d5d1fc641e86ae8fdf20dc35745058fe614123f6c7f10a091d063f785048e7f1fb4282473d8fee141239dc7f50a09)) (q (ReplayFast.packedGroup 6 0x4a860988633088d1cd624f8734a53f123c635529da18600a4130829ea53704f42285299891e294a94bc66d233d4146789883b20a20eb484652958ada0dba599c4990936123459952938086020a948d291093212745235291956e126c529528f892e0e0a918c4cb06760f12133c267246149b626591bd24da00a2946c5c101960f7a8fdc0c523f54a2e16892898ed21dd28fac1d523e943ae33a8ba88ec7127c2cb86d303924404875919e8b030714369809f0ec515fe2bf85070b011c660e2871f0e6e1c62943c09f038a440486280d4a50b044c08e8028a5071ef4208528183a6474a8a7c4d50262453c277527f820a070c0c2527d8392440293dc66d0d25495692a8184a4f349e459b849f18e149e624e8499163549de09c829aa4eb0f24939c7b10fc949c6265926ca4df0a6c324826ea4db059408a8192a4d7094488c526981e609a2933c4eb22f745ec3485265883611028cfc6d5233d498e196832b0905498626581b123ad497e00c8126a4b30e1492c51d5a3aa1eba92ec16f0381496e37a84f8a4b31ac435a9257890e06cc86e4bf58cde19b45fa52558e6e1db239ac15b0cde1cd40c350eb8fca1a9c8755253843e1732276c49d09d94946239879d0ed9487e1e583c90a86487c1c1524f814a493638a878882b3002c3aa410182020562925c7a30dfd492602e8f36a48f01048a08028a48b45ec275524383ce1bd48b152418f8a1f8a91fced11ce60844740523d8f9a1f82905c1dd098a482a91dc1cb00e2035a91cc317030e1cdc3bd523789920f1290dd1b306691d8e2cb921a898f1ba426347018f861f7c277412b825a04ac12d87630e0148d60b28167005148ce2b680750b92447406c5231852a09b2917c56d00ea46aa916c59f24571c54401522988c20212913c3750f5a0f22323c6470d9948961ba92238b5e0f22910c5f90d9908b62d7822ca43f1c1c39d521d807202a290dc0b30b56449a90cc15b030d485e3f1879906dd485636a84eaa4271f94406871d0fbe1d6405985ab224620b410b80d6a423056c33782d0a4171bc427c51eb8dae0c5c34988170ee947663cd87e4a3ab1f1422451d180e6035a2c2c16b0b0947168e785caa37b04840c949ff8dc227fa38dc72f0e3546ee0ce8b46a3671d2c3c451af80e647528b2c1b902a944a633a837508e542ee86182a0978302e41e54bad838e2eb25dcc683091105660ac81848c7719bc0ad8309093a1b540e484d50fbe1f843b39125102e0b441678185030e1a4c34890d1011a16242f280e9013e166c3fd90d30ebe1cfc113825b0c7616b43f74bb5826e0a7a5cdc373171f16a48f54b47862e42ec06a4af18b5627fe8fc91c90b951ce62cb86d3093e057433683750d2646ec23947358d260b8639c883481a32d1c18182e101a22ee457881c9173609244ff80750e6a2e3c8fa877b0e3e46ba5d8c6170d3d2d1e17080d117721cd45c781d523ea1dec38f8bb113fe08fc5a3877f00ea2e6a5d8cbb101a22ee45e08735171e07548b2848f176a05ac24581d9032604648d94bbd80ea441a5d8c0d117721cd45c781d517822bc45d6c49d22c92ea60b1847296f304dc1504a7580b6081a413c38509051cd612382e08e3344a40c340d185c21bc441380d10e322e3c5bc8ba913fe29d42638af103c613e4245873497532e3c3788b7903ca2ef25bcc6f109ba0fbc1fa83e9175227fc5cd8bad00ea074405a80d70e2e1c743ac87ad0ef20c5c155820d0d462de441683c907960c445a38375068a16dc5da8bb10cf6193c3664bbd897e13e238cc2f901a30b843788bc101a22ef45e08719171e1b5c06882e10de22bc40e383170ef61c7c8de84bd09f2078c53ac2c314e946f65cd8b8f038e2ea412489ff013e47625bfc54d040d1c665e080d105c21bc40f384f9098246f2068c2e107ea0fa44ff8b9b175a01d405a80d1171e1b5c0e891c481a30b841f78ba907ea27fc5cd83e9175a02d406882f715e1034603a849f038a027c06887190e3a44943bc818702b62dfc16f8b8f238f1b5c18b44c783ba131c27c4bbd83ba130427c472d8e5a0522170d1d1238e0b845de83030ded47f60b58486977b471c5dc82e10d9e2ef457881c923a22e3c8fe91f8a3c716a41e451d186360b828e3d1d105c21ad435986cf177a1bd45c791c7098a2e6c2b691e3241627fc0e88075062e1ddc3cc8371241f0cbc1e2520b83ba2e6c8f1856d2416204440987b30efa47c40cb81cd055629d45bc845b026e0a845d891db175a03041ef80e500ba48362ab835ea3c70fc41f189ff175a074403a91e2a38f2ef417086f5171e474435a86cf15e2071c8fc87770ef61de43cc871f101a12f490689ff173615b403a91c70b9a035c2d480ad078a2eb419783df06860db2906caf1171e47e43bc880d173615b4905d123047a2d1a903c15d092e47b63368472a3a30b845d491d1177247b49035209843a3b4a903c31b0ded47465de82e117521ba437a8b8f1782165c5cd856d0b92204c3be91f1039a118453a51bb8f3a20ca170d1bb06062ef457891d1171e071c37091f90ef61f9c17084ef1771481605a85a901ae08742e64585870a121a170cbbd23762bc48e88b8f23f21de4406877b0e3e1b840e3868705c20e6c41384c323ee27fc5cd856d00ea17342e480d90b0a480e29890ff240344242cf51f783ca0fc427c51d185f2) (ReplayFast.packedGroup 6 0x354a687cdc90a6e35c2105cd95041608923a0c0f10df1095e32a80d084a71464315420b84a6095c139820b0e8235c413e8db28e8309cc105874104f2353a3a0c27304160c44189827d1ac9095e12b8dc91aa64afc10e8cc884af094c6c18d6b0bca343c12b8d59043a360c6f287410b12368212bcd0f04ae35d4672c21d0fb9095e68783630a8617940f8831f06220c4c6bd92bf196e013c0198203040a005c2888d4b0b12095c39d8d5d0f2233941ca4d7b8bca087495f87410b123302687cd831bc235c471192bf19c60d9468783ad21fe46cc40e4d6b9ad609646d94d6b9ad6096618783110626369c1014253861e0c44189825304b235ac6bd8da7803209c428982049af70c4418982029ad70c441898d4f1acb080c02d821d1989082e1878311062609ac13485130032082a5e1c36306d22f0a12cc30f062237246b88e291c4636cc18f803f0bea09ac13981f70e921e1c41c8d0e84a7360c188831303e209646e48de11ae2388c18f92bf19c60d9468783ad103a1e043c4874b21fe094c10285410e7e16246d34ce5878e0d4a3c6c08d0149096612c8d650f1a335695f8cc88f1b1e343eed2bf19c91e363c685891ad51e366bd87dd0e8217b43c647dda57e33423c6c03f1b060c441898203040a4afc3ee80170a22333466a878b072e0d8c3c0847506660ea466e47419af60c7c96a81f10e821e343eecd8306220c4c1018205257e012400b8511199a33441ca8363078e1f726bdc03f063e4b540f8839f0b0e35ec129873b0fda1e1c3a790f306654b566c18311062615042a1820b00b633326bdc39f007e360c0fb87490f0e0ccc1b18bc3a57e3332129c30f062209541298bc29ad74afc6604d6584b24afc65b425983e2360c1888313043a080c1028d531ab235ec6ba8049002e14442a0831f00660da46a5858904ae35741ca83c70fba1e2c3c687810e8220742f68d6b1ac9095e2c4831f03e20c3c188839f01220ccc3c0873f0df2096412b8bc29ad70ea42138d6a9b2b08946ca83130622141c10252d38b121cfa947cd470449452600683409b33162c1c04d978a220e526cac22506820c44189800d0405364e1e380cf0b8a0fea6c6c4110f7e1d226c2c6c1036a107c21784849b070c44189855700ce082a6a3c31106263c9267ec6870c1d0a3e047928f01510896112828e997b43ec964878897a3176c1fb434f8a860d3a416c05d06bd10ee04780a8844b33f465e8747100a08941398d4700761d24394810b087620b46c18d98905b2f441128273105a0b1c3064d839b06363221dcd471b06364c29b85351b0a10ec6cc4cbd9a8e00ec1128273197a07da6c1cd4703d6360c6cc87d31b063664416822504e61d1c40291489b07351c01d822504e610d46c285371b061d240fb4d839a8e14dc01d878721f60ea46cb4bd19a8e2f4410d8d9497a3351c5e88cbd8a6e14d46c284351b312f466a3828f0076089413981f70e9232f46cc8d830e5208941398d47007633f40858311061a18843138c37056a2f426c1ccbd1b32360c9694d8d8862364a6c1c2250516360c2f684211b194b4e65e8d991a8e0894139828f007607dc3a487870e521d0c3db8cfd021a10c41478cfd1a8e00ec6c9849f092e43ec2088d850856363265ecd47044a09cc147803b03ee1d1c402882d197a364c8a4c8431b2d32f66a3822504e60a3c01d81f70e921e1c65e90f1085e3612416c5e5105a360a67ec0eb01d236349698d82997b18046a38225051e03f414892d31b1a20840a38cbd229233f2969c30f0622480607d85ff04e145266cb839b075a36146c0c53b1a3b010c1a0482d861e0c442f085e304e203ec6c6428f99fa34741128d9725a6351c1478d990a6a0a246c1827321fe452490087450d1a1d3c2cd8d8121fe1d24389874321a600dc89d8229011a4b0c16685ab014a071441681850e6e1d72900d2d31a8e089413990ff22924802969c5891b014b1688980a4a2930ebc9628d928ecb179407492d304b61d943af8729102a452408552d385620acc968c10b23121832966c5f504d54b161d6843d1b094b0e04680a8a583162411451138e1e1d121aac3670a86013c1aa4b738a960d7a59fc8050c1908961878311061a4b0c6a382251b0609ac8899269258217d46c68d1d16ea36641618820844b351c9618311061a08946cc827d16ea0b1416180d108c6298a112cd47258a0c449618313167e0c3c5b98d47259a33f46cb8d81006e43fc11282230e921d14389874f259e0eb41d78d850876364a967c30f061a167c054868702f20c12966d2cd1b3214d46a352cd9a8e14dc21a8d84a5971794306481b8c1a206c964c74b03ed4b1e189830d01c2176c12652c3a5860c349648463258d4b2615582b114c94b1e96182b301a14b1696082751b054b0e9608d8304ea351a960c30f062209ac93485f51a3a36641438d46a57f0c4418992bd80b6080a95dc5ab0b95445e1f69116a5730c2433787eea56f1b845a3c1d1168d48862fe9220a56b19bc34952b3813e07140c352b18de207941fa84f8a55f18cc32b52ad8ad21722911c0b9244545ee0ce80d6a2031b540e4917b220149d60e980b524ea13ba0b3c1750d06121205ec0bb017a00a20b2c16702ca4aae03d807900514aa60ad866f059d496e0f3925aa54f1b5424784eaa10712341ba9082a54b1b8c951c1d309dd))) (q (q (ReplayFast.packedGroup 6 0x38b42f180eb050a35ec2074841905e10bc6e6848b09ba137c42084d10d0e160c6fa84dd09c2138c713839f18ca317c688839f0a5e161c18f803910721e243c187150e9e2ca42cc458389be138c1c883931a22160c28880171c4e44dc6f183210a5e1d8487b8838908320bc65a8dcd1a2200e418f839b09ba138c71388390f121c5470283b71bea023c42080a5019e0ffa594c08f0b5232ba420c39b0072171412c422d817208b2417c4dd09c2387c5948d3f105e21045928cb982fe3442420c1b723ad20be0db91d7165234fc70f882f05fe2102647c33f0881210642082811ae52ebe150826a9653387c27084df0232047c65c882f10822ebc716861b1652124415f8c8e96530afc5944baf8d7e1adc300869e9083138426f8baf09222ba2417c82f09c2137c4204cb98232387c35f86b709ba138426f8c8b164a125c64a84390d3d32d61dd8e04995f1d4436f80a3195b0724525c72509d521066488491165520be27084df091e127459147f5a28e041a3b4c0eb0bc644d23b0cd11075a389a3a8c6df23361c968df85cc8e1f1c3c37f4705832a13ba31cd1df0ef10cfe196912e859b01741ad425d893e027c0e286d3237648e212cc587045314bc65741fd87de482a02ac067241901465259299149901160218045067e0144726828500860114726802b00aa1ca4877817f0e6101560218e790bc62064421873080a3015419f822903fa014414385350bc60cec021802b001e43fc71487430e921d140bf90d70f6e1c4c3a7841108d20e5c2178ec51b263b3a028c02b04520cfc29a81fd050e07ac2f18043064a1f4c41087430e921d1c3db8729100a104420790ef0c1e183426b813102fa05ec0bf86d10cda18cc349882f10661f143ce844908e6023c0058051034a10bc66d41fd84520cfc29a80550bc60cec02180450056003c14181f70e861edc2088469072e396423581fc84530cfc14185e30a6a00ac022804301d607dc3a388050c1e10bc72f868d1cc507f62178e5e82671834329857c80ab015419f40f184b60ad430640ef811e0e9412c40558b06178c02180450056003419280f1049e03bc7268e791cd203ac29681ef011a1d4411482270266015439f413380861fec3b04055864a1edc37c8411081e04cc05b81fd069a44643b4805481df03c4127802b008a010c6d985830bc60c940f58535059a07dc07580ef0e861d1c6588cad1cc63944869873f100a44ec114860f0c1a16b433786d10c621fd43b482ce81e3010c022825d059a03c40758e52859b14d4006802b008a010c6d985e303ee1d1c402860d0c1e1b443a2874f03d6160c19287430e7e1edc2888411081e135c221866d06be0b344208639085e3a5231cc63903d6023489d86f9061616b409980b703fa0d3438286ae859b3a6475f808d069a1be212ec00d005601140218db30b06178c65c8e4d196a39e47348e6b01d614b40f7808d04ba0b343a882270e4a1d3c3b0c8410e6310bc73a472581d6178c19287bb0e4a1fb437f840f21de04cc05b81fd069a05f439847518a22160c19287550ea21efc00587ed081e110c1a68cea84bb09743b092c09b670a0c1428e4c99d70d7c737433f808601147328e7b1dd20cfc3a1828121fd0cfe02180451cca03ac73d8ee9067e3b2c19d8011001e434c3db8ceb04e609ec7538db3072e11a420885e11d3536ce28c8e9a99d7010c01580451cca03ac73d8ee919d638a22f3c50308210cfe0218ee9011e010c0228e651cf60cfc01583a70bce02a4675c17f085e3b8a2f3c3a70b0e14c404781eb19d633bc192870d0e2a1c4c86b88030e92360c1c1859b0b3e36cc235846d0b8a1b4c2d4914d1dce15ec41485410fde179c39d4e9b84de0b2c9608e9aa19f1c9c38847318e0a1cc2714d0e721fd388e3db87229bcb21043ff88050bc60a144214de18d86177a6e4c67b090136ce295828103ed369e27883f69b27161c1d38d831b42364c2cd4da1811e0e9c0524d83811e161c6c14d958b0e0e026c1c3a7070135ee3e08d6b8e56042a6b2c64f253535762848507079a0d746acc0170729353e0478587074e433c1c04d0f806e00c471d4cf78a6e00fc0fb4ceda38e1c243b94ce5838e48e22f6c0f10bda104266ec8050ffd33561d4833699a311ac2084ccd82a20212664cca919ed3316289850b0af932be87d87fd0b3532a610681be978711241a183de8fbb165c89346b98caa1832147c589108109662358382844b05fc96141bf837e1ae46878225043a4afc12c8cc4841744242cd41bfa51e089495f81bf044a4afc5e187dd1ab2343c35c852b043a32a410581f704fa09ec676843f195d082e3a2874f0e921c4c3a190d704161f741dd83b51ab2343c35c852b0736337466890e30b0e0a3a660c313061a09325e1cd0f0d72339411247dd9a1e1ae410e8d591a1e1ae4295820b073608946c18bc303ee1f7413992bf1a9e3324666833319821e243c18589011a1c543a792ce9787356468786b90a56082c1cd82251b061d243c38bc319aa08925e1cbc306651f763ee82249ab3089495f8d0f006200dc6544d4fa57e32a235cc225257e1ae2671c08f07011ae69478d0f0432338a0dfc6cb0d720c4c18681bf0bbe0932687d28f1ae2089495f821f196d082e1128d4704151e463c8873a8137026c37c4ccd86c60da4666420b9b2a082c687852b0a52) (ReplayFast.packedGroup 6 0x160e01c85829b9b14a46e6482f807220ba912c0b9244944a60b19128a37b132c8de528f8a6e4a3a879c64f21e5343e01f8d0ea38f071c8e345858972161241cc31f10711fe60f787f88fa707ac3e941a787c6069a88bc0c1222d430626f90c0a51f00fc1994cbd8a6e32f2113c08d0b12089a941c475072d4a061c480c507b5497629c866322ed49362a385490d9948e62759273079548360b58484a4170a041428e7aa3bf14542868576a37701941ad5197836206a40c951378b1a0e6283ac54f06b9411e03081c09d5b411c756907506ce416a756d1371d59411e82391371d51411e83a9046a3130d8c7e150a3a0f20d8c85151479d223904769913b1ce53d667ac827b050e40e27accf7b04fa3d6283ac36906ca41d289bced106c63ae2897c1b7036a449e910826ea1ef138c06081c0a1e7108494d489d892213aa44dc89b113a148a873c1c703a207344e150e38fae1eea863cb6d016628da74dc5b90a45069e255838524b213e40d381ab090e1af486e4e99816a16a41e54e53812a11e41cb4cbd807e32f2728c6b50d7a1a7a41ec1df107a4aac26f925c9c5b16a43a84e2782ba381270fc1c9030938560e992a69c0b07240c34df580760a1c1dc4de98bca096a6f2c4dd09be313c585849d18a11c0636d81cf0e024a826ecc28704fe35426e6c363232d36e62478ab699a303ac6684ceb8f6e103a561c5f50c55096612c821b086a355a12cc21b158609641b185290ab233ec2f6803501d60cd43c4872b19d6041c15e810c99d710c465accfb02fe35ba561c421043635a22f3c46b0bce03ba1b0c621172d096612c84e109c633aa12cc259043a0d8212ccac31bb203845618dd91b16016c65a851109ba137c27183ff07f217141cd80811bd2003c0158043073236e412c8dd6996b32d410d8d5a997f010c3b0436189c2138c6678361197d36d60e990c6993b07bc29292d29677327459d45ed8bda1bee6b58d1a8bdb36d46b580f11a9a10cc6b785ed086e355a2f6c3af0b120234292831f007237346bf84231ad220e437d87810f121e0c16587b70e2a1d3c11280a90b3e354424b85ec9bc71a343044dcd863e0a3c3fe88389b6b35ac6bc4db38bc618326d4c01f024d364e1da8d349ae71e2438a878c993b32742488ca29ad7086c07846278c4e43ea6a4d0d71b0534fe1b483631bb22b0c6694d1181c20fe2675cd4906c2356a66dd24d066532e658d849118e12ca68db8dfe958b1ecc1e44ac389c2138c1664a6d816a4a023b0c05b010517ce079826e851b03841ff42258bea03cc146826e81e317cc6e68d730a6e344401c80f11c3e089441740f1886203c2112c7611c3e34fc3c48715044a36a23b0c43901e1189e3c48715015108963138d110be6373401c82248dff195c40f87f08c4f2b142f9c43501e10ee62f1862721dd03c61dc8dcd0ec203c46e683b99c5a344421b8d3f083e38542178e1f1b52389c2c48de484ab1bfc3d18d8281e303c401c8d1081e338b429990fb0f0a201407885e30772095430682871ae50ee62f9825589ba138412a8141077117ce69f8e2d01e2178c29990fb0f0a20143048a6d158503c6716853321f61e1440287810ebe095427084df1c2a0cb48978db50be61794299827f01d203c2561c4331c3d0ee6329846684ab35cc5948dcd0772387c65c8e1504aa37d42358e27073e161c01f83370f02435c561838299730ee470f8e2704aa37d45948dcd073e138426f832d225e36d42118d3f007a03a419b87890e5632e40834ac3811e34421dcc43115861e243958b291b9a10cc69f803d077238b265ac05d226d2b0e7138b291b9a09546fa839f066e00f45614caf8a821cfa594c4351c5a107c70a85e304aa37d421784371652387c69f87a508d603ac9414b29883e385412a8df51c4e161c2178e1f01de3442572c587074611ac1be47038e061e12388cba515ca12445d14583874243ea1dcc41d1c2a03ac59442558b0638541dc82550be7108c69f43b989c2137c27183930722007c1a6c51908350956713839b1a2200d46d4808d09c2137c19585831c2a44bc6da80e904aa37341dc8e1f02fe02a43888727020d0956688803509c2137c19585831c2a44bc6da80e909c60c7c12a8399003e106c2f98e2d107209fc180cd6b0f110956297831f1b5216246888035011a138426f832b0b0638548978db501d207bc18085110a32106c00c88390df644dc3c087891bc61be4395834d0216095439f45838b063442561c4331a7d160e6b98da90b0634fc7138ac3086e3732561c32510721bec3c482cb0e9643fc139828304ea38b46da80f30feb17d413745839c4e03f42c187f51b9a10d42178e2d0d7e1adc0d781b71c3e064c34f83af0d1a2c741da8e048feb00d407583250fea20e22c1c17f1c3e05e465a817f1c3e32bc2c18ac2995f05fc6578e1e996b137426f868709a232be1db8e0496530a140854ac58ec23732561c42f1b992b062478a9894db1a34713433f89c2137c19f4a49802e0e62417c3ab21f5189e8c4860e80a301443138ac9093a2b2a313c491092e2b42180c4dd09c2137c4178ac115862ca470f8491091e292456383010c36189c5368ac486031adc27086c50cce2b141808a6d85f629b415d8a96965320bc35b84dd09c21b1421888418cce119a417c82f085e373442081191a7e00f420e84311c2a)) (q (ReplayFast.packedGroup 6 0x4c00d8082a76b151c2e153b380b64e329d8c7d70f054e9e0bf810d0012028a9d0c2c5159d03960f283eb01c92f7e9d382ab058a2f7a90dd3a1243608741079004a75f15441024bcb97960ac454d4bcd979a0ac454e47f98b161d5c3fc51c18dbe47042e552a18dbe4a8427553ad807244429d5c07715394ea69d593a91cf14eae9d4820d1d0d4ea610c82131f294e569ca90071fde083c7725395a72a39e41088e86a72b08749ca51c9a39247c29d3cc2f274b0acc5e54e3d9c7a0d8c723508186d20d9484053a38ade15b456951c9a3924c126ccc0911b314e867418e7504223b7a9cfcf05041e3c329cec2131f2d4e6e71b82111c8d4e6678282171de9486e7f482171f2133de67b8537007e486a9cbc0eb22bb14cc8ae53959f2a085c7f74f8d809a013c7c6539399ee46cc9474753900a1d4a7c9cf931d0a39dc10a8e669d0b086c1068e849f27087c10982191f254e4629785291fdd4e3e29585310a6e419a9c6c551040d4e2e2a88233040d39f674b82111cf94e26402860f8bc6183a702c1c91c094e1e1628bf894971b7c525538597f20b0c5514e81a70a3a047395385842608647c7523fa70a48fa740c20d1d013fd62b7856d18e93e1e7fa8217043a3e1a7facfa3041e3fd29c2d385042e08747c753859fb6083c7ff5383807a4442899c3e722654e06297915ca45b1624046922d01494dc6297906a8c4b189429f533da6e24cf29bfc6df0e494d660e493588c731b8431c91f8a68f056c6725315a62a119a99ed34726794df698385690e494dee2b485cca6f305742488e1ea6ef14d40bf8df4a60b1b842e551ffa60a46fe8df85c89e3b0d9478e51c58dbe47128fac1d50dc647fa88dd11b23e9187630e8666a6eb0e141ed5373a39247c29b8d347039a071c5264415882a119a170c66f02b60b829a8c66d02ba125c23842e185c21a4a3b7d27d0ede48428eec16f26a14156259869ea0a305ac8eb4f1383a6477241dcf1320a220ec1d783ab20a944a69769128958b2b143bd51dd813e126c8ee536fa1ca35929b6c0730ad218cc09892d2a6d71364319912ca6d3165c95a5367893e30c29b2c1cd03862782921c3e3248547de08291f6a6c7123c57f536183aa13ba9afc4ad0d3d4d769ae935f142e0b044e5535f85720aec4ed535d81a227c416389c6a61b3b041419079a0be41e41b28ed4822f045c8a952f585ca4c32344c7ef0d12195a029c05325e94d6e36a923897631af435a8bb0a6b3056c70251f784a247da9abc3f3077d491624e92448ed720343b551d9a3b20dba9aac25117b14d4e2488c0ca6a31064244534f81820f6a9a6c6db0dba30b29a5c49118514d262cb8c12a68f07540e481cf14854d162a78358a673141c99c5343a11e0e748335341960e1244615533f91fa257c3038964a67b2a6c0e18b00a6771b743708c58a67314242e15337893e125c63453358c463942999c58d07291ebe83d836520c51c161a283cb0f5e1eb43e287df0e0a4afa998c0f705a609a2981c633068a4c0c224532f89824ac2055c4d501562272890c17522412e8e24c848f17454cb6248815d1e3544862589120a6530d1499484eea657151c2bd5329a4e62f02993c5130a32170a992c2b901a14c8e14f829d0276081a92ac1f303ea0a728fbd2a902b6495274dc5bd1d3546668cc8148898b13148fb5321897a47da98fc263176941c67e283651f79411675b907106d2411298cc6d526314c760b58192a63707244f053198932139a702ce0509d14c5e9399224a3ab02e409a91d485c30b840c25245a48a4ad28eac3450c7a4752387c70f08cd4c5620f8450a3fb15bc1b8470f8826359225dc4bb23f902a638780a8a6271b6c277531184be43d2987c10524fa12743f187e10e5e44940a4819b1c3d3eae09a84469eb33d647ef8f4704fe3eaa702d12b1c090b7616e930d84e20a42171c2e305ea09ba8ead1d5079546268c48fdaa1ef076487b47718db215a42e387712399428e851905ea31346247dd530b82624c261a2863308914c1e36f84eea60b1b7c27352ff8ad24bfa981c19f07953ede1b483671f6d4c0601f90faa0ef41dc76952ff8dbe4a8427746298c5214fa97ec629067214fa97dc0f703814be67728ec7074e391a97bc41308cd4bd62a28356a5e70e7c19b52f1827a0a823b8c771102141fe772906706ca41fa83bd05d06ca41da977d08f1e720e8483351f38fce1ecc27384ef0916065c8f952df81ee4b7a976c7cd0ee94bae1438cbc89db1b5427650759f86019c2e09074a5d3119c20e8450a5cf0b2454e52e59f7e3c1c1d08fd2a5c712dc34f52e182ea0b6a7e1c067040d3b067398fc31f753ad67608ee706c63ad296fc2d304dd4b76007801701054b6e31a812f22594b6636d92d7839e13ba96acfdf04f23eaa7e4ce7b06ca3f227e1c3651f854b4e1a291cd08921f0c3ca52cf883e35928ecd1d909dd1c062018700a57f0d14224504b86ce0da4825515188be0ffa055c67522a1029e0558001014d45c68b884eea54f207c40552a18fca20342e34fb9a5423ee41d38efaa5430eb41cf8efca5373eec1d68efea53303a46f450bf863e42fa714c0371c511d961428764a29f073c8a751af839646ba790c58d1e411ae629386b89bc714b46f15297891e4a5a133c06304cd2bc63708af0a25f03dc897489d83922272713c4911c4d) (ReplayFast.packedGroup 6 0xf419943ed818216d41f690dca06b02d48ed927327b940c6882928ea0570acc5ba5029a42e4c1a813d3070fc61e6494a50258ada1b7c8e7500b83a64c4a7fbd19502113d5e0f090de9d43005c00780809abb0fe412483f68137357404d83ad04363e9a6aec3ad0136409c1d7902b074e40941cd902d1aba3d5c7508ff70a9a176c2bd850928723e9c3e9874321a61edc8058397250611a49e394192051402e1d6809b002e081c805822b044d40362c78477072d3d6e1e685569d430eb404d820d1f4d38a604983d107252f461cd8bd09b1b176c2bf4d5d875a026c1d784332055026e04d83af086e10bc7ad435d9aba0f341a0800d001e365c1ae409b87360ebc1d38d8d001e026c1a0842f1c5240da04dc42f075e026c21a903e81370ebc80683210736026c750853b1f5e40f43e985430e8632742f1903a81370ebc0278faf013640ea6c6c41f288a36341d7943a9b1b51046c6804f075e10d4217903f01363eba6c6c3af1b1a10bc8184d8d9b1a14241cd8341001a0ebc1d3851106ba0f342179034a88f0f341ae5445875e10bc81b54438f82103aa20cd8d0a120ebc1cd842f1d4334747504d8d885e3632a1fc5db080136361d78d8d2077107c81d543d8e5204226c6c40301d610bc21a8d8ca87710bc81d4e29a06a3574818409b81d60c9401a81eb050e1f4c714809b0e8536361d383af073640d47d7903f20760e5c2f187d308d23632a1cc5390a7640baa1bc64516f14dbe9b790f48c8f138432352d1a44209c23eec6d30fb910662f180eb25a105be0b78419090508c6118820681b30b4c13840d381a6065c06c46058c0a16543474ce58dae057424b8ce4a56f02d495b523d89d648f4239528ba3f2056c94553698da64da28dfd1bf233550d62d594338dbe1c949ee54318a2214641379322a85750ac797542f857a0b24068542d927624e40144897912e22540145325a85a4c9455a542d85760b1c53451a7864e354a7e5d1a71f9550ae82f83ad214950a682d83ad2141509e36193b3054150961d68fdca22700dc0fb911301414b9e16292e6a8472b4c1618c32a5f7145c287857882730c4409c92fb2843191414f51ef8a76152c2be4d53a09e13c441d41ed9952354a026c1ed009a051c8f7541f8cc64782a0ec1cd03a2275a8eac5af23a9167e2c4859ea19f48ac9614e0383de023437c4d6fa19e042a670cce11add35ae27084e3282533866b58e030bb6138c10c8ce11c061374146541b801e0d02a0cc5e3082144065ed80cb0aad187e24e91008c2b187c30a8522a827152c1ac417382e6504aa0bc413090520d641a877d062d50562a5882ca82705bc0144b67847a2d9aa08c5b52655324e0d98488977305d45dc467f8cfe1a042914a2d99260924516540f8a6620baa06c0c107bd0cd62998334a81708f45ed5409883a3712a03c41f1a15501620e8e20a80700e49f687a106651efe3df88188d730a1435c5401886e34ea9ffc6eb0bbd4ff602e8082a793010c9e453fb8082054403f50bf869e1e2c85f53f9884635029f6c4db09ae4fb28d4cd0b084633ca19ac33523524fda711ce2321dd349e2198d26a7ef178c26b84d90815438e26b84d90bc64fc4871840aa7e3135c26a93f0a7eb4f9c9f9c7c10e961f4a9f7c4d709b2178c9f78336a7e31a3425053efa352102a1bec4db09ae161c1be434f89b613641a753ed811e0dfa9f5c17f27ce438c25153e982fe128a9f3c4d709b203ac20653e586fe435c3ea52418b0e0e0a838d30724821122117c0b9045d1fe60f787f8a02b0c4432286cc8aaf019c2ab5011886e064a7dbd011202a0d9c74543b982fe0ee2737ce6f1f6e41c28d6ca6700e227ca2abc55706b939be73b8e6d06c639ba7c0c07700ea271a7b8c5110a1215f240dc53510353da60388a4496433e047b4839d1ee117ee1a28b208bef17ec2fb86cca173070c0e289ce94371b44337921121721a422f8caa300e2286a2f7c5f10bde1b32320c0b9235918fe320863f0a454f8e1a1928ca7c316a42e553df9b42197c6c151cfa39e448a9eec6df25454f6e372869e903f1b6495187e30fca207c40686570d5617329ecc3f307814f5e2d580b3245d4f561ac934527a7154c36653d183e608e29bdc01300360202957c06106b54a9e2b485ab254e4aba12cc6d926f508be2d7922304b208ba9e7c5a90db215a42e6880b10221f149e74f6b9ed63dda9e7c7b326054f362d491c8a797020402b805d07bd4a9e95385cca7930174040537d8db24df23aec5750ae642f212cc7b30eb9043e12c80f08213043c0018108995b1b7c65645c786ea16a43698597092619b42e388110f3a1ecc239819d07914f1e07580e920513dae7b283631ed54f1616182ab14fd4f0e36f86d518694f0658093919862125c612537f992e328c24b8b34a6cb15b42e44df58a6a37d2133c0f504cd4d3629b9390a63f072c9b252f18db24d325e0c5af178141d6324931e897719ec25d4fc38c9e4bc25edc5571f8504ae097812a978f2f6c5e38c1297b70aac1628bda978f0acc5e34bd7a6fe4c1a5e2cbd705660b145e245518aa241d25ebcbd7055630128d9d1b321fd4ef69e093bd18254f0616282c9152513e60f284f89ae735cc1995199839e46629dfcfff041a3f6a65cc21504363e42635ccb918d54ef61618ab4a777004400c8082a773151c29d857aa76f)))) (q (q (q (ReplayFast.packedGroup 6 0x5144935927f12be245c8c18890899b04bc3ad8964897704d44a884bf025e2594194832b269e24fc267893b0fe222cc25d8949099a420a3f8c4cf127604d44a88329097e0cac9a7893f0986237c09789650392126c27487df0f5a48943f844cf826a254449b8329097e0cac9a7893f0986237c05c85af09aa04bc4b2830b065a20dc17784cf129222cc24881c909d21f7c3d68709079604a41a289411aca114448b86430566257a267c327099e0f12177c12f12ca20dc4a4815d02c622cc177892a906f12dca2a47f192921d6e25994548d1f04bc1818964897f04bc4b2801d002a009c01184bf285a1324a2f44bf825e259426188df10ca02cca2f848b026a25440e984e90fca1c7426688b3013e035209ad45f025e12fc4b2412f825e22cca2f84b5026916060e980d4826b1604194832b026a1a3c49f9117269e25641f3859712751a3ea2f8581025e22cc013801d004600543ad89590b2e1a3a3adc1351292130c46f832706564d5c3ad893a8d1f132ca1641358986237c43280b312921fc4347813512a21b5409788b30d0e130c46f830b05fa0bac99f892b08aa118c0b18941229e22423f8c13512a204bc459848b091e513a347c581025e22cc26188df0656517c26584b5127625242cb89590d1e21941f6893f0eb74c5c3f8468f826a254436a932d03a6499a2c0c13512a21b5409788b3265a16049c58949091e20dc347875b106520de996813512a2160409788b3271625242478327065a180422081191122073c8cf475b8fce139a2c0c5810eb51fde194832b271d1d6e49d875b0fe304d498c89508eb704d44a884990daa4cb48c74581825e512209ac12f11661304a2f412f864e0cac2c0931312a204bc0e2886507e20efa097c4c311be0c2c09a895f28a21b4499685811e3e4c4c4a887f10fee1d6c0ad812e8fe3135c26d8949034e24fa3add31312a220dc0e18891288220dc0ca875b026a257c36885811e3e130c46f830b265a5144196832b12562ee44a484d70fe21f149848936906f4cb4196832b12562ee44a4815d026a257c36894510986237c18585811e3e135c3fb931312a204be950870b025e25040988ed8825f0ca41968d6508b6245c09788908eb70cb4195892b1772252424b815d265a04d44af86d128a2130c46f830b0b023c7c26b87f30f3a47b4357875b262625441cd8329127e518c1f18959269e219441b913ea65b0cac196866f28754c4e2c08f1f026a257c36894510986237c185832b065a13540e4849d09d61f7c3f387f3257250ea78fc4c311be0ca419585a30b5616bc4ac9313127d04d62c092a108be254436a8f1f129211544a084c311be0c2c9968131026a224448b864528a746145bc52a18986237c194832b016602e4432893f21db0f9c9a74f1f88aa250422f8951093a1b542c084c311be0c2c194832b065a2ee4258892b0902498c0ad86bd03660f8449f80b908c643b444845818652160495094531e3e445c4ac545392a2072436a893b093e130c46f832b065a24fc27587df0fc21eb48928817244a488c4a48bb9125648641d392b4a54316044a881c90daa24ec24f81790d0e0c9c195832d10ca20ec27584d10fc22ee4892945312553c7e2c0895103921b5449d849f02f21a1c26188df064e0ca4195832d0b56165c89e92a10fc2205c49b92b512562ee4268907d06c641922c0c93b064e0cac2c08959209e518c49f893b064e0cac1fa8865013e20ec78f837509522522a31c329065616d41f483d88b03130c46f8329065616044329463127e0fac9a754638986237c2d586d3093e0cac19684db01721ce44a48bb912564da441988290f664ae4a28895f126e476c22c8940898708f42615461896a4e2aa2fc32706560f0c41d893aa3571b648d5539f8e3a1f9427551ab816a16a42b591aaa7334e6410e939ea8bb0ca4196812f0262516e48f94599aca2692a2bc9bf1342270445489a926da25f2261c23b09853ebe7f682791f5d5156195832d1b9147162d491c48c7749f4276863a9e3f0cac2788f1ea8a7027c90c545186520cb431a8633122e35944a044c3847e130aa27d38b1291512626588b29c2b0fbc1dec32706560ef23dac4af2715130ea1c893f12b216a443280b50986259436987b51c2a2544a28922f126d1ed63da88648987256443284c312921ed4a2444c3a89e219426187b580ea24da261c959287224fc05a944d12a2130c8f187b50e42035ca28c1cb1db3118444844c392b2009c00e850d0046145400a832d06ea50b426189370af615b476f846b1db1513e00e8015010151360e980d728971c743f293dca8930cac19684bb0cf622cc240848b096e12b449d8951288b027c6da544188b62502a1cc5c1287150ee495866d1772252270ac0b503a6035c38e87e52336385493e848b12924e2c459543986520cac06583e0a78f0ca419585b507c14e3e2da83d8a71705ac931531da0c63abc824c36720914c4e1f283d8a1c3032c87052e58fea439407b8086a52b1914188829f053a06f409d938b0d99461e322829d230e4c8a8e0c59723813ee67dc92e4a4a3075c98e524fa552056c3379250a42f154c327882ca39f05c404b51958dbe15a48ec50dd8ade47621aec3b506b911ee23d844084a71424129503fa71e4d347df85251f79184e30986190a4540f6a148f2aa07720e401c924ea06f) (ReplayFast.packedGroup 6 0x222c12184c30156235c44588ff048a091c42c890f03964f5a1a4c32b065a19bc33688f51772241a179c3290b5616bc487911712050b9e194832d0c6618d4267424380460b1c06841fda85e229415f888a82470464220402380461184121897d0486270401184571352048c36d811f03fa233c0e482c50566130c055892911de078409b8f5705ce0bcc4d083318b5e4ca2173c01d002a020486f82b31251090e09182e704850bce194832b28720fb44d5934f284e24da173d4610046115c08f81fd134e26bc247897b0daa0bcc05591810fbe1f943d6880d049626ec0eb801d002a0ca4155892521be020488b899d068a2f0432188ea849715b41a385cc8487092c46582c50485092e4a4812284870bc4055412385ce008c22b89a51372047c4ba84d9118a26dc09186d111fa143428a857d0ade090c4da88df049621e4198806b069226648e687710f2a1e6c411868886930ca419580e1269d0cc60ef90df0566247a125c8df038a22cc917424392ea15bc46283290496090c43c80751d7a0d144cc88371c8d090e19581df07da437c4cc891f23aa090c472424b803a005404082c5049602aa173c9b703fb0b140fe412386520cb4319863528b5008e49f8023136e2284194832d056a119c6b2891e80471144194832b104a008c1bc91df08a6048c46588b5119215a417384a9097a13c446188b9269e171c45e42e791920c9c19583bd1172165c9a190b08247477c1a5831d064e0ca4195832d0f6a048c260844106920ef41738601122e0fd4198897b108e25b44b789690926165c59090b120fa4194854908d0ab615846e6840506ee456a198c33106f6165c193839d20ce41942b48493135d0e76194839d080d0dee4c5898306f615a431986fe873b0cac249839d135e15a48474407a1620d8c83e43f5877a25044c4437988a22094011801d064e0054194832b23be01fc229837905fa220c45a8855119222fc3e38ead0ad201cc45e84f11dbe3ac476383e3073a22e21bcc45105fa232a1a5c6d30da226ea177c87d133a02cc1774349860e07f2198c4d909ae268a0fec2f30155009e193832906564112011c3290656518c011802710aa219c43787b5098207f4229887510d60d2443840278de2518c194832b265e4ac41fa9321117a22d445c84a908a6230c83688be8047518c28f8027003a1434011851b0a2a0054194832b0662220c449889908a61ed426081fd1136227c44b8349868a0dd4249906e8663033ca31801d063a0c9c00a832906560cb403f8453108a224445e8991109225ac70a87b5024601cc4c0899509263b1476b8ebb1cbe3abc1bc8377080e10141a4834b007a0cc489a48458656219445a88450f6a07f44b7896906ea124c0388ec490cb0c9c194832b00e622041a287c71d723aa475b886507de3aec1ce898a9103114c19588bf0f6a13040fe89a313060dd42498ec48f8f01cc05a81cb02624c248f387c6904b114400e8327002a0ca4195832d1152270446787b5024613044d884410c02114c4be89a9104a26fca31932f03fa2684440807f131e0d1403983751d6d209631986d90ad2195c41288230f92203498589a12872448c4774451927e11444dc88e11282263a470c9c1115212f41de88811c2a23841f1845328ad238625e925b058e02aa1dec3f10779114649f895111c222844db898512ca21e44af88e51356266405c85af08a126ae194832b21d92596459845111be26d44ac89990b5e23944afc2c7098525661f287f688a31b440e1945d11fa0ca4195832d12b226ac25892630902055c0d886bb0cd211449b589a492b31b440e1945d11fa0ca419684d70cda05740d292db0fe6247c3199458916702d405988b291c32544193832b11c212f41e148e1804e007401180151316225c4b486d103860b1c26180ab11c20914123886b27ae26224a8c93f12820bc405588a1058e26da4a0c32b234d24fe49f89411293127436a81c909d61fac3be82f1238e02aa4a0c94105fa220a4a0c329065a0b244a089a71aca0ac4492494189ca110c233493f93820b2445442e38156130c28f8027230a0a94492813705c60a6a49dc245015524de194832b07ef0fdc200892f81820f82495c56b21b5245e337866d125d23f6183830b09862392479c6e10b99237e2d485ab11672664a1c88e49123130445e48658982232a422c4c1116920de19487f7222e0f9443c809f13091fc60e3815d03091d6e33686d70d211c96183830b0986235a347d2892551190e12180808b0706dc36644cf91e6359448244cd8c8a0a7225fd0d70f02160a25dd3890ffd11b612380aa87e7161c1cf859a86f716ac2d488e1287226021a3c5ab0b522674177d43911d504d6297859b0ffa2072097c6df27ba16a439240ab8986009c00e850d0046146c18e83270a2a0054194832d108a237c185812f12ca12fc09a895109aa24dc25d868f11660724055942d25423c7c1f3883705de0fcc49f894912b2170c24886df260e48e49948f1b23e61f7c1a3894102521eb42708451079218b435d86c70c860dec3f985a112be19c423692ff0ad241842979102815704bc4b280ab05da24aa055c4bf025e2594194813512a21a3c45981c9093613a43ef87ad0986237c2668949244a24fc060832b07c20bfc47e911712b21b7c2d1815d0fc244943b3830b0a3e009c16580ab04de)) (q (ReplayFast.packedGroup 6 0x24f4097895486f3176c1bc446d86f201fc01282a704820ffa228cf4f04ee3eca215c0d703ea07cc2d48e9927c2478c90285cd06421564292855f042e3e1c7c487f90bd217ac3f74379804a08fc1bc440782b63c4a1fac3f503e64efa1fac1f3042a086c7c7437986f2006c28781f30a2e004c040857b247d0de611e8024817f0f0421783be80ff009403f8379017e4f4435a932086f3009403f83790a1e145c2bd83ed8026006c04081f31f250f2e2558398879307cc91f437983e616dc37883ef047206ac8b1407f804a0de411f807e86f74e649cd8e3480ff08ec11e807e84bb143c28b845f0af101fe28e82a700420e54287801300fe13041a0883a80ff1474010839500fe21ec4cd8955118e02d40e8809f01aa2d1c38b86a30dae1eb44de83c906f60dd44d6407f8a3a00841ca807f06f60974436887f10a621842d4859713fd097612e88bb119a22c42cb81d12799097604f81c504ba16a405a92b70fba258a12ec99f04ba24f203fc07f05da0fd41e5809f038a0fb44cf899319ca24f21fac86d10fe21cc39c885280ff0fd4436887310a6218442e849500fe44a48f843f58796027c0e283ed132624f449684950dc24d1a1f6c5a9016a4adc06a8945244e1c5a1e5c8bb118222c42d480b506ea074456291f086f71ba4256867b10761204215869e86f3009411e8025047e0de443482a712fe259c05a898707f616a4263898d04761b4c49c81d1245d0de643482a712fe259c05a88b7038a08fc4c385a9047624e4370922e854f032c2e093d0824f176c7404025824e0a9c01288dd03ea07cc148811f110a0b1c15688e9099a2362153c127004a237431088e9054e0abc46c42a7804a23740fa81f3058e45cc442412791a6009415b88dc804b049c1538379004a22140e1837b11b20b7c46d82a923ee0fb4474437b83ea07cc2668025110a23a417882c111a500960fa81f3004a45cc46c402586f20dec01282df11b6094417c824705ee23b447388ab0cde1b4c954876710520fb4348437b86f20aa44744025804a0a9e17b88aa804b0094093c2f911d900960bc802500260dec1e58885054e0bc409343ed893a117c47142a78c0207d40f984cd0522236415388d28797118c1bd43bd83ea0e7608f829086f723a4303837985e2234a1bbc38524ad0d2e0ee91b4869300543ae914a868f070c954849d0eda1f9c90a4331868a1eb43e183cb0d564afa177c2ef2549099613282da865b196c33086cc8657315c5868497189d0ca602a921716f10c9e2db9426863b010c04042e78392071c0e28a1280ff071c0e28860804704f432792e8803b118c04140158046118c1a3834900fe008c00e850d064e145400a832901060adc155888b111e191418e8621065a15ec19582e70cce3ab406e90b2865b0d1c03f831d11421b8c0ea851b0a2a143428f8329065a0aac4478d6511360d241a587f7113208fc19888868697008c03f83470556223c32282b71116188437585db0ccd0d1e23684c3003a143428a8015230a15ec1a380831f250d2603f8893068f118c011432b80fe228442888a327ba074c36f87e5242620344439439113247a42d4925285cf01fc450889911461b8c0ea85a9260e1f7c3f28759101a173410a864105cd01fe03f82c3127502ae372861c80ff0cac8c2801d002a050403f850d0a2a0b0c05582470af63e4a195c2c309850c7622f802285eb446c95242f386d2405a177d0c50efd0b8e183815d19d9092e32282a082473abc75d83631dbd008e01181230155008e179802322cd009e082937880470bcc013802301560bd417180d0804f0bcc23089b712f61b8c9b087e50e3a092c43e802700ea08fc3bf88ea804f0bcc125887d004611844db897b0dc64d843f2880d0e3a075422b89a70d0e26ec8ef8347206a4c142e682ef0ac6035c06a8d4f00d60d9c013424b85e611844db86e312f64d843f2880d049609244dd42f380460b1417c80aa85cf08f4443424389920f0a0fec6d9254d048e17c80238046048c48882bf1381048e173822b03fa115c091862d0486269c31e94531249090e31684570c6618d4a29891a8247090c15f824305ce07f422b846105e61b544d3897b024616bc05c87048247090c01182e703fa1184179897b065626bc28f850d0c56048c3f2880d0e3a212c1a486d509aa0c744ce834b10fa0bbc0e98377137625649e3898b03660de41bd8931250e0bac465437b8932074c3e58ba9233e0e9c06a432b86560cb45dc9461126213b4465437986560cb4334866d091226ba1bbc759061616ac89f912325761fbc95c80d5258216242b1855d0cd61d5a1a5c32906564d3c4d59117131624dc4dd85970b46172a1a4c023048607f423082f30a3e143431587df057e048e36a8327065a139c93e848b0246232a179c2bf136d07f601181fc85cf090c15f88eb056e130a121c51f0a1a008c31580d10e4a1b4417383490486115c23089051212136417988d72872130c48181d509de1f7c3f785a9047e243a179c457120a136447f846112120d2417386d10e4a0ca4195834b115a12740e4833109d6240c3ef87ef0b4616ac17983e1121e21640568959250e24021a5c457120a13641a48725003a0c9c00a832906560cb40eb811928c2110448384cb12024c643ef87ad0fde48942d182f312060f840dc808102a9090e01180d10da2) (ReplayFast.packedGroup 6 0x218615e82b71521217624586bf0d6e1a7a42dccf10d1a33a242cc54d0af517ee27084e30bf62caa1a6c34d0731215e2888a7490ab092418e48539b860d94669485189ba137c1958de50922123c5894849a4820024a0c45458a8a20f621b8d428a8b0c840f58531086e107c6a28d211a721a342a285e3045e0e6c69185892205208e1a28c888a3b178c2f2851d1ad1203e2c48d4c8fdf4b2440146c9891635fc6ab8cfb0bda03f440784410a3b0cfc6a844d38a5200f487d4301a1e200f418042af84720932151ccb51a350946299918d260108be42982a306061fbc26f86c9045e0bdc42382510572118c42242a384a2122c35f86b710ae20f2128c22f0d92137426f8251107a0be44288c6b10a60aec4114251845e214c36484df05ee0c0c42387ef05762122117c6c909ba08bc42a8bf0845f1b2426e8853174a09441178a2484a313741228250845f13743648853174a08bc5b1823b04a108be36484dd10a62e94117824704a30adc607422f819e0b2c12884dd0d92214c5d284df18d2138c63081bd0d8a0ff46ff846b1bde08bc1c8839303f2146400f826f054636ba128c4dd0d92214c5d284df18d2138c2708c650d7e134c19f885517e219d41578309181e08ec122824716c60ff463785ab10b236bc63882510a3a2f6242cc6330db224aa157c33f055d215e30d869e90ab0bb4175883c90a70bfc17e883c855f1b240de84dd0d8a0abc14f8c7117b20ab42318ab0855f06f426e86c5055e0a7c5ec42a385464d52428d35315f9212e9928c1315260b045c14849a53e31da423cc0d091e3052422cdb9155d20f636484dd09be20dc6398c69092e2c5a41bc825163a123c58a48258922127463647ef8d92137426f87ef1755208e36484dd09be1c423fcc27b1a8a346c13e8d2484f737646db827b1afd1b2627184df0d920e4441146c98d921afc3fc85909047208c68a83a51bf1208e1d783a31a0d1fe628484df09c60e4ca0d87f91ba20ebc68147f987520eac68a447b88ee11ea3fbc21b04324be22aecca90ab918f631e8faa8b97031406485ca88330a140a384188e0714cc1d4868d0e060cda3f7cba3174a124c5d947dd95da125c5d947c7893245e23dac67b25c50c1e0ae83068f4f12e40b5876c8f2301948234719813e1c623b8c49922791a8e35181928edb07640c9475d819200a225bc4df096e19648b586cc8eaf05740e4923c8e73074c8af43538f220d4a034c5170a9a152c034802885af0b5c18247258da6165c93d4705a6de155c7e146b58d861ad433346ff89324702309c1cb00e645bc12c454f8a9e4f4a00ac0150c25185600a86148cff005433f4173802a05ca351c01524691a2600a875c8c7f005431f465b802a42ea328c0151d3518d600a883c8c5b00549554165802a059205ec0150179187600a929c8b97005494245bb802a49b22d7c0150b7515e600a92468ac700548ba4523802a44e21fac01521790f2600a90c2805300540144379802a148a12ec68d09f907ee046911280fb178c012c28f19ba378a00dc01b00fa009415282b305560344178895c80fb006c0f98578804b01f400d8923004a0bc415f88f0804b006c49182c51229006e0fd81f5003607cc00984cd04ba0f24012821907ea0de40408e3687eb006c0f9801301023a1a1e4c245122a0adc16188f10ac6223417e88af08ca2eb448e402583f6009411581f310b60f2412685cb123201d473343c9804a091c17c82f71242249c45786d3038a4f5c48c437983f607d400d81f3002608641bc8275056e39fc48a824501010de6298803711e243fc17f82fd05e20b943a48745124e22bc48a89130e261d3c8e387730ece48441bc80cf04921e342cb892086f30094115885b049a027c2e290f884bb0f2415282ab0b5e091447c82ff05fa258c0f983f5048a22c4012824912aa16ac2ac825d06f232b44a645af90ae0bc443043c9819e07cc9bd8e8107923e4a2b1c2ff124e16bc45341fb8c3a07ec1e48563004a08ac0f982f1049a18ae0708f928c3b07ec1e481f30b963e4a1e4c50f0a2e1e9a0fdc50f0a2e07ec30e857a83f7158c01281fb0c5616bc48c82ff05fa0bc449388af122a1b5c0e383170ef220341e485cb23622482315d3b7079118762e581f31d01172e00d8013049202022e3c0870609158e01281fb0b8e23c42e5885b0ac6085415b891505ee091c17c88af1242249c2d58461123a17ae24e87508b97171c01281fb048a245415b88f08b8f07d40f984cd00fa15e612492fb07eb3e4c07083f480fb07d40f991730026006c03e8f930a1e133428b81270af116be0fa81f322e5160e22b86508ac7158c44682bd11e1158e15882a5111115867c38e7d1cd115760df82151ae1156e0da858288db0724236451f8b5623ca28ec6ef2529146e0e790248a2b0e84a01450d8cf64152267c2191d0909960b68264898f1b8c9b040d981ee0362261c1d5283912b637193c28187005411580250185122601a93a688db1b54922442b83924c3a095c1f102550fb624887e886f322c424e894c860f125c93f42a782d612d48eb425d84920972097c039258501fe90993dc804b009403f812f054e08ec4a642a7860e01fc01282a7025e265c26d823d10ee02d40e8823f13661b848f8877b0ee61de438f87b3101a10aa097c025047a11b41f6855906f247d401282a710c2))) (q (q (ReplayFast.packedGroup 6 0x109c6bf451d88c6039c329827b004a00746708433083a147469c8d450bc64eb467a451d84f60434012851d2706178c594451d821a46dc70744df880a18dc223433f89be09ea149c05b16fd09ee1498d571b86340c0738dd5004a007467084dd09c614d413d83f907fe0e6c1db85c51b7a374487f910921f909ee6e180e10219094687f8037258906f6086801d19c2137427183b71a2106be289850b0af5043613d8cab04f60a4c66581bd021a039c6788535035e009467483ad0a8906f613d810d003a338401f833e835f00746708431003a3384217801d19c210cc13d8ccb021a33c4012801d19c206f435b84dd09c206bc36284e302aa119c20e86530cce33646b585e3199e09445e8885284f70864086ccbb003a33842f0827b028e10bc32980251aae04340788d6b0cc6356c6bf83650a3a4e0a2f0c01d19c217842198d1a8bc306f426e84e1035e03f40aa8466884f4e5c6b4433f885e332a086c025003a33846ab852906d2464c6b48427067e35fc0868d508a8b46cc19944df804a33da086c53302190c060128d351c1e37fc9cb8dc28547178c64e4293803a10bc670427b821e346a117c00d24bd009600e8ce101ce10cc012410f803a10cc67040e7803a10c46704025804a35fc1428d1a804b0a041418d44803b039c0a08025003a03c410a810e836f2e245c5848f1721039e00e80f10436039c00e80f11aae10d46bf851d19f617b40bf86b9050a50f440c410d84fe462a073c01d065e039c08786c881cf007410a80f0804b007435b84dd09c21b14420401d803a039c21b81b7004a09ec6744025821a039c21a8437003a06dc1808293045e0a8c01281471b2634c2012c10d0bc6137407384e1035e06f421b801d02aa119c3298cc3004a32aa180c86f1a890a4e0db801d01ce10dc21a885b04f61a340a38d4484f7051c6a141b781ce10d435b86bf09161a7c0d781bd086e00740aa84dd036e137c0c98050821b06bc0de80e7086e00740aa841f086a35ac24586bf0d6e13842718ddd1a7233640a3810d0d3e2afc563834515590436073841f086a386c3468e18803b039c20f801d1ad20a4c00ec22f01ce0cec19c801d1ad604341068d8a821b08bc073833b067200742a285e1021a0c0413d45e181ce107c1068d908a8b08bc073833b0672007421a8544803b016c00e91768603039c21a86b70d7e122c34f822f07360c046d582810b12480c68c430181d6137427185e3050e37d44218179102a21443db9419081e124441142a381ce10d435b86bf09161a7c21b8d6b09c2137c271846b1906314464883451bda34b414285e319a21efc421429381ce10d435b86bf09161a7c08680e7086e35ac24581af036e356c0c982a30bf6214213dc10d01ce10dc21a8e311a8635e46fa817f1a29043613d868d021a35e213dc10d01ce10d46bf410d81ce10d41178339021a0504231827b041a45dc6ce427b8d1a208441e80e68267435c3db85e6821b08bc073848b036e10dc0d78193086a0cec0de86c5010a4b749dd8761054204cc97a80e7086e10d426e84df021a09b43fc4133845e039c19c848b09be138c28985190af60e649ec40e78266039c66582191aad04363ee849d091e2baa073c0e7087221a4086813304f6050442e886706ca32ea13dc133021a039c21c8869045e0e6c26e84e108ce194c6bf851d197614cc1b28033103a44443c282bd100a219c3438608821b08bc1cd80e70872083410c810d04b70a0c65e413381ce08bc2458151010a03841e2410d99e2367402d8f3681cf122c3938441067e21ac180860d04f6183401e81bd0d8a0cfc14f9157045e0e6c0738db71b3a0a4c08683371c61043607484e109be1e043c4875f0e56096c08585e102824eec20d40e7867e08bc1cd84e109be14cc8788785100a0434073841b0a2617842858132821b08bc1cd870321e21e24395803d021a05fc67f4703a1e21e043af80e910d918360de86c5067e0a7c8ab822f073635146928d210a6609e4149860d2602346a306c5e509c2137c3c087850ebe20146f4860d01ce194c662841a860321ac0de848b0e4e110419f8869035e055440783011a8a34942f282790e06350a180c33f04f60cfc117839b09ba138426f830101ce03a420d8cc71b6e17841b281470a6643c47fb878502f2201467e8050860308bc1cd830110e21d7c4368cf11c620d940a3938090e308bc1cd87230f02042c878886f828e33c2180c22f0736331c6db8147060121b62f292990a6643c41808785056a2cfa435c1bd0d8a122c3938441067e0a7c6948dd51b5a0a1407485e510da21bc665814702161ca440c886a90df1794074828522ae36241498de90ebe2054435c8431ba11c9e393886b10db34a401d8d5690d700e401e8cf4901f203c01e80331965203e694802f19951c9e3938d570e4e49741068d888e4f08bc1cd880f197a198c21084dd09c235a468d80eb08ce050408587270f0a21aa407c6630a7208bc1cd827310da346c13b8d5115861a1c6bc852f101e0cdc3c1874f0b3217142bf486d845e0e6c29b93010f061d3c14082730cc614e4117839b04ea349456186871a86167c691486b845e0e6c87d83370a6e35e2434cd6b1ab635ac24581bd09c21b1426f820d0432362c667925d22ae016c14f8f37191d219e26e84df10a204645528aa7091e2ab2432c2490109) (ReplayFast.packedGroup 6 0x19e42324117826e045a0e0c1f903810136017804c85c7135c17141358b1204d2302c6d90c09187692a861c92234a4416188de921f0b2450b43cb87960efa484c01109c10e661df8399120f12c41e240d981b20a42474d10f11d1241647f890395360af45c54901856e0af455048ff856e0b0c53845d78586299a2e8c5d10bae156a47ecc15093a2bf2447c88f03e60a6a47cca4d093e2b4247ac8f511a60afc60948f591a62e0a479ca91020a2bea478c8d315c20afc58248ef802e081a450c8a105860b2461748ed8db630da20ac467082a359232dd2550cb503de07b80e691d7368491590fc91d32a4c1558a7c91cf1bac33348e5960a0acc57942a985522c42393c3a70e4d238e0e78a9285530aa457a48e191c238fc1cf8e4891c30eb41d08ec891bf126424d8b0691bb093c95446479d9e051c7ba42e98c8e03c2138c29105d209c2135c2d504d5236e04a839291b3183410348d788ce108c6b248d3856e046e16280d08223046c0888028919f1ae496f9172919b06fc109820d196d232e10c8ec091931ae4316c0950c5905c61878170918f119c327931491874cd446148c583f208140e0c1bf0381230e5d8856291830eb465e487d8a9e21f2455c6b10d7a177a362c8ab15220b14555432b86561b14589849118a105c60418171106d025e0d880970791210600f8095051a210245fc25f176922f601e8eea916b50bc45a82b7057e2a7a45ac8b501a122ee02193fc9173085410d8f8a916f083480448b585920b1453248b39f963bfa458c5b72765224e85b8892915f186c9ed48ad8d663782011c02308cd0f061e08340883300bc20c48ab85920b0c60248a9858a3122453cbf9270a0aaca1b8bd2914b0e5482748a3a70e3102450d3a11535227e5cb91791701113e00e844f01cd226e5c191f51749225e1028897040522661ac835b112f141c8a4489381a20b148154891987a310c584849d187a45e45fc484990921e441418f7a911f21ac14f452390d62ed20cad2d3068a06548ec41bb8a3a148a0d6c1ad03760552446c3870b21222e36d86d119452226299853726e23fca443cb3b093a123c59748838d76220a442c49d26c5220e2c8886a85b71a0c970416d82da039c07a82da910314341cb487f8dde17da43ec01d06bd21ee30682028d371a5c34d487990d603c243bc6bb05aa0a7a325c64b1c7a0da478e40ab8c8a02aa43ac6e509b921ce0e082088c973c4478c83671c75191e323864b06f121c65ea82a918a921be0e789ca8a47148c220469b8d3603c2436c86d1ece39841b28f6c90db21b41b483631cad21b672a83671ec521ae326864906f121a62c780f090cf466496b485d8bfa1a121e0c42f0781216e83f904b1d660d8c75f42f39f6e216c1798e8c90b70d8c1b28e9690ab18fc333414b8296053c073485388aa0152428c6bb0d62199a424c7911e8d210609f80e6907b18fc0de444f889e0d6a41bc14d02a6039a411c8231e0e149478248238a5614c479c45bf8b7e1e3240eceff1f3a00d43c64815902a1d2240cc67f0901205601a87290e26468a3f6cceb0e451f7684f882121291e4614082851fbd11962178464867f0cfc13644658f22092423246cd811a0942232c79101be1b343f6828d0a7615ec2888465002e36046c287dc901f11fc3fc47ed836a14ec40787ed0d7615242ce8636901f174c99547ed836a1fb435885d90b3a15fa3f6c1b50d9a119400b8d8101e21fb41e087f98b1e0e623f6c1b501e211fc1e047dd87320f023c8c7910bb214ec3df857d0fba11940df820d1ac11f7626986cd00863dc40428465002e36040a984e1078211fc1cc47bf88c602123c8c6c9010911966c091b701c2176c1ff83ef08ca15fa3afc5cf06091c9e04782508a0b14b42c3832308d6178c3f685050f461ef44244703806a35bc6d0417382e60e3404b46fb9fb205fc77f46cd8086020c42a86c988c615fa362c49d091e2c2a0b8c17102da00a233cc53b282236040218679076a0f9c1f080c901011afe0d591648d730c4409b80e68177031405d83fe8d6f073c03b90268d031b6c0e9807521b919e6a0693ca8cb30e3c3408c9307c118de29d857c8c3f14dc98040c3818608e2306c06300be039a304c03502fe43ba2fdc0df01cd17de32286668bdf19bc30f45ed816a16a491745e7850e33da2f0c3950726163c24245a181ee18b200ec01d0f21153e00e854e869300741a4432d803a0cb22cec01d0b3915e600e92d08273007409c4545803a449a291c01d0bed147600e85ee89c700749ea44e1803a472a26ec01d2029134e00e924c884f00748a5433f803a4882180c01d0af10a3600e9140846f007411b427b803a19e20e0c01d22a906f600e8522821f007432c410d803a1682078c01d0d99039e00e81c08013002400180a4804b2ccc41b401d804a09ec18080f11a7e138c270810d059a0d8c68281bd1bae0e8408786fb003a3384218841d09a637b46ee87850bc6201435c4025821e138413d8025003a338426e828d1a6a039c01e8e0f083a37fc2f1833f08ce194c40d8d62867f0a340878d35003a338420e8dff01ce383c0a088211ac50a3608684dd09c6176c146430184f60cbc086801d19c21374270851d067e119c0a88431083a0504180433f821a1374270846702a200746708431083a050419f8d8d0df50cfe13d8025067e)) (q (ReplayFast.packedGroup 6 0x24a403d81df01b60f042ae862d106d215e0a68d850c6909a657580e10672215c06d807b03ea01e40b882491252077c1e0855d04d203dc464485795d60ce4231814d048a08f4449917310ae223a61fc0e115d5171e0b385c6979710dc0aa4aeb886e06b40ef90df047a458443d824908c625be2bf8f9285c702e41714675961a314c6278c0117da19d494547118a4e3fbc2968ff08a4f14ac29385251fe5125657584950e2124b6496896e925314ec4944bb39fd20834802492993021192437d34b1609125649484951765130e261886e9753130c5d481cb14252cbe5978a369753130c4378a9a967b1b542774b399422284c2478a18910b22149a04b3188fa0e4a596c5891f39211e7598eab074e38ea246c84709321232437c1d310dd0cfe5d4833e87fb17041fe4b21a1ce290a4d0c9a106092aae26a84d909b631ea459d279116631da494caeb15d91236423848d185510fe61f8b8a804b10fc0128b171672124c59648b3a4f22cf424d8ca4904b08547ed480fa78a2f2a33cc6791da2086c7394679843e08647ed45059166086c49444b795563b7c10d8e74887f209459043838dbe46c2002c4e50cf1000e04a880e800300c401680331df601ac7198eff087e3c242168f010bc6000c01590c906820ed477e843d1e0611ac20887bd073600040028f070a0a14043d2838286a71b9425b432186420d4a464c1df11911cfe2d285a70e7d13fe40284fe935f26bc59b8b3d091e2cc2090c00f1b5104560908115005126be4d7849d0922327a5a3c5c101962d1a621c5130c924c8a565c48d15950ba635982e8987f074c4f84c0d893651125f8c1d326352f5679a8f03043a39125e9c2c517a30acc501426981ee09a2590d33716412bae388848d09362baa5e0c05b06392cce84390e116652ee65dc803500763bfa5dccf47006e3bba484d331121209a25d8c4f50ded2eae3ae83de97530c3c1344ba39316081a5ccc3631d3d2dd675b8ec706c63aaa590cc73092a326a4d7c9af194923f66038c0116422bea46fc8df11f92d8e36993d6968f0b642ad80e6967f3b9c10790089677117c2bf4b3397b6080c9d7805f07c12cbe24e8a3a8cf319e436a86df194d170e2e180f08ebb03143ae4b29841e400a2e1c1c10b852c862368be0863f0c7c192905685b3039c16c897e9237246c1034b1d82d6120a58ac1d324252c2e73d8ff1042e3e5a57bc09f01a51b1e01c8efe85d31aec36186c705d118b607b862c95eb04648a94af39c6a087c7824ac787420eb48474ac5952621148bc47fd8ffa166a561c5070a22144c2f98522957f451475983af1c752aae10c821f1fd12a9675a9081209a0d9c83448e591ca0b141558af6950701d47584a7d943212744f04a7983ae45840c94a638cea1d5a32bc6db22e21b6c32b41e383c6437a435c86b16f1172e2e586be93ff03cc2a249c18caa149c20c49bf90b6192c1d783ad26390d661ac835b137b14446ac49bb87de258a4dcc019019a03da4dbc37321c126d62c4820a837711540dd926493670eb47574229875a00e411449b18b1208a23fec7fd0665049e0938f92812f06e404b4945a85e29a415f8ab4809b0c94075804c926f251449b49af892e32624d6c017201926ae11f8bda8c2f185c31183789353133449f420b8a62082c0fb490f93520b0c48749a993960b144ed49a79f4e09e47e049a5934a0a0c13c8e6a934b3a9c13a8e7a9347019c32d49a185b613424cfcc01058a31524c5c019131526760e088d89323155c4c8499b841a38da4ccc8d3180a0afc5c0499787be26560648b7e932721ac15049919f860d648dd85530541263e2e080cb047126362ed904e9317005c0bb860c93134c8c79246118c2239d41068e828c2308641098f908c172aa42b58aaa89ff184427f860a86ef12c41bb493f927e262453282ab14c5262616182b116e9261e1068e4e930b18345bf4983a85e2aac15f8a669303152c2bd497f81ee09ba4a2d42f057e25124bed28d049925ee0f68cc9075a381a4a0c167128125d61e283bf08ee1fe24b7cc050ad6300a4b6d063197a3fa22a7c54f06bd25ae61a848f184d25a66038c01091e2ffa4b3c5af04712596336875692c712f41e2495f923e07da2a7d1430a9d063e0c7818b01cd0f6e1ed940d0b72394a4aec31101ee49da441c6c3110525662839190926f24dc068495184de4c9c2a240f781ea03da3d3c16b12a11d7e3d3875e926f0b2449b4951896a1db2434c86912a125562c6839092a329a41618b82929b03442b7856b173124767fa891c929316341cb4945854a2a0a4a0d20d060924fe15e82b7054a29e249ecfbb284a3bfa49dc6e50ccd21a615e82b7152516362c688688b7f16242df46158c2a1ad2494d05b1252421245dc8bb08c9175e43085d7170124e626e8872926f0acc531491f807e247a498c49b162524b62b7856d186524ae35391ea90f30c4443c492987423caa30ec6450c39249e3268a74924b4b9ca1149238a2214242bd4921a5ba1d8432d48bd807222f248fc03700763bb240cc4f100450f2e1e583c4882f105c40c491d988215ac61f491ba286070248cc49d15a9245e435865a922b00448ac488789ca221a3abc4910ead0b8e0e382e2826b0eb409a49138a62167a412c49b10491c96249872491171b848e1426b8bfa09aa33cc6d9111519662dc865888cb) (ReplayFast.packedGroup 6 0x327617f82fd05e22c1a313c0390c4d326e03c88b4992722149e04c8f927a086c81e4c4384c6310a644c46301a1320e22f8b1698f708fc5a84c7783f23f0a636c0b318d71b6c03a91d289ff43c414284ff0f09318e04b88830541311e6238f9a98a3016c02180809893016c0404c47a03208640708e8e987f15fc8bb812691c324545d5408381063fe41068fb48eab0f1c1fd45238736187a04dc06711c1020e82185231d4e3c3c3aa90410136020a3aacfb5187e148e821852300b6403c11580811f6a01047878f61050244ea291c75520823ed42918c3f843a3a9a291cc3f1f6a1d5482081f3043a3a9c53a92bd0a0e1444291493b8c8a24ea3aacb7f00c615343aa820481071534041820516fe018c3aad4211b1a40e2041cfb5208600c4041900f0eaa02343898787207202942ed8075251e25bc8174bb38bb6174c5d5408384562eca040c08100f2020a61fd1b720712f2e02c8ccc9767089c8074465a79211922fdc0db0bf52da67e18bdb26dd2d4e5bd90eb17112bae1249177158f02140934a7182a246da4d4c2f3136a39ba43ec62d21c11136226887c92df14ec42c494989b2135c631491fa76243ea097d22b025d240e428869e91ff26446b2459fa58648ac2cf48bb838a027c91948a799722eca40dc5a90b562da2133c17505b6099c07342a3864a0a8a365c97f04de007c066437586ea2e3a35bc7e5033e479a33ec3430d6d0e661f4910c866302cc2d58612862302d488383310e2d01661248059282a11542bf429d848a20aa02cc249124601642bf866300f222ec07092dd01b60a7449e883f209e50ac7299283072a0f7c365828300f222ec9dd92dd276e037c180891f01c208f414982490afe194c40d85e3041a3ff214ec24900b20c442bf8079047a0a4c122865d07320bf417288a711d20a74127845f0cfa24a4161929122f119f603c824918222a4c5a8851b181d0e6602c8079048a21a2188c2490afe199432e866300f24b7402c80db01c20c441ef934f0d9639442598948862309242bf8923035e01e49dd8245047a0a4c9da83110b3a19f417f826f11790c46070824500f222ec124892325ba01641ca904f062223a202cc249124601e496e8059117603841cc48bd935222d2146c03919b64872089c91f1179016602c804101c201e445d80db07be092499585390afe4d3c946829326ea1564146896f02260f14245807922f2117c47f411388be01e408982451205044e1e2848b251a091403c8249109229945a181130a362e024b7c4cd049e0f1424583730b4601e412482ff04be091417e896f08be4cf453884ad09d61f7c3b38aeb22322b1a575cbe9195a2be2563c07904922d4c6138bff0a362a62538cbe7160230949278c3092df45e422f8929858629345688a8d0d1f1a3c8e3428d80b2010407080db07be09249958539035e01e49dd92f51251016603c808301c2036c1ef86cb01be0a3403c88bb078a0164124932b0a7206bc946942708660364494c245124f01e449f48e38a362d0a28fd3730a3d07364718c0f039a2ac2471c1d511c51a4e36b869291c3152ca2343f989e2369c12483f8919f004400c8080819b015c06640459dae01147224183838a027c0c148c98ada329a444c88914e207345c54899886610dc1e1488f8a760d0231acf2b1fb618d48504889839e075453247f988a62262121c7f90485215e71c809b1d491fe63da87f90d3d211e14d892717691b3647088468d9314c438846b9879e06b22adc3e1035b02540d6855a8c6b1c9c84245a1911241aa23fcd7b21d111f60f9806700510f6e731821d1e9d0ef699c932a871b300c171d1f518a509a662b8257a3ea301a0efc095072906d6331857e835b11fc1cb4165961a47d457d4113971a45e45db4079822601e40d6801b02c906b608981df01b60924231857f029a1574073411382260924364411383be01e408c90df00f2046411e8112823b45cc5bc85f9119d044e0ef81ad22c221ec7c940bd89620e341e14079817a036c05e80790492118c2bf855d106d02f61228079036a02f42318256817b044c08e81df0d72006c05e4257836a047c44941b583be08f403c8249035a437c231887b12dd05c66008c4716ba2c3462782e318ad01e6230807880f708347fd4079848a01ec0d8807908c609cc12b81b5036609a412480e105fe05c400d863482e315fc01284d1107e24744b6407b80f2095c0708269078a0efc2188095077a16841ce407988c6095c070807b00f206cc134845702e248dc47a883f209e224c25988db06520f6a0b8c305003605c212bc24508c609242bf91610866118c21c8457023e09a4366885711ea26643258aa50fba095c23e485780aa3e4a366d16108c6047c449913313220e6c8b084630872047c13480cf133239bc179864b10b61b343eece6f05062a92351cac7074e414a316c0550472263c9a245bf88fa3c6479c83a91e6911f623e9067075642c223ec3af075a418a1a6c2f30c9616fc42d40f981f2025423e834c84d309a40ef849500f201ec08c842f00361a8a24ac119179610bc8cb426995d6036c61f8269092a10d408f8d1d0a1e05042178461083e215c17f80251eea1f747ec449595d6036c61f826915d634742878249125210d4217846108c610dc42b8849129a125484d4269886a10dc1348291077a2bac07083390492))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21a417588b50c8a08f45a381d9027250c405088d9040e4c8c0c590b5001a4b7c41d850b068102860ec82eb00f20bf445a8b47047a2f6c06781790a262594a1081910142086c10f8e351cf20ebc21784b68143028473b8e471dca3a5c298808d10ad028610c80011f463fbc7d88f051f8a02341d780a1009e12dc38681f110f9064600d80cf02f240fc2df8191008e0f240448bcd10ae08647f78f05075a3ef242bce7710ae391c13a9112979b086c10f8e351cda0eb473c45bf896e16fc10f8abe95cf1fdc5734ba3811a023c6234ae78d9a087c5734b4785fa076403c8249117a22d412581b905d625940d78f9296432ab41618c0695d3209495e8678950301e41248bcd00f2092416182ab15012b9e65d92ee94d73f247e049ff979630fa455c8ab2215265e00e835a80f7265c03d488b901a222a39ac6d30e6921ce2ce887293ef15f44fac695084d26e67f0817f1e910b3e0ad82ce9173265c4dc807b085e229c1d7899c80f722e403d4825904a083410d8ffe904b20947c749b99372083410d9006933b2674106821b1e19265e4cb899d075a26e67f782151f29267678282151de9265e106821b1e1a0eb48034993896205da089c11321ed21060898840821b044c086444d822611322fdc1130bf51b2e08986ca84cf044c13348d9822623624c5c113168d26060898ba29213044c48445c38226170a4bfc11313fd06ee08981ba92f7044c4ce454f8226153a4b2c11312fd2556089898a81ef044c07b418f8226063a2c6c1130b1924e6089895490f7044c49c444f8226113a34dc1130d35052e089814a906f044c41b4873822621ca41ec11310f51836089883c8b3b044c306435382260d4a00ec11300390d260898348865b044c1964579822616722a2c1130af11476089854489c7044c28e44e18226138a269c11309c1109e08984d287b3044c213430182260c020dec1130379043e089810e81e3044c07840e78226039a1bbc0410ec105360428463029906561c290e0829b02140a6801b142e3dc40ca897b17a106562bf8a17010a2f2c2328981032a16d423084571426505436d83770882264c508899709920f942658a1907b227841b98964932f02144c08bcb08ca0ddc220899308ae50542bf81951ee23a841cb8d8d271d264e50b8461142612cc25a8a1913c249f43ef8767057e0acc4f88a0322e6093c12f92a9140d0dde04284570afe06542da8981198a285c4678465083a106c1598a0316f21aec6c68377107e282a0caca17010a156403581949303285c042855900d626040caca0d1412118422b8a13141e1b6c3198194930315342bf808508ae20b46c6831292f714e492e899284f7044c00d910b04f6185a4a8c49d039249f4895921891bb034446e942f14e523764a888dd15d22b9c9b68a3e92a327d49e789f691bb071446e82c914d5237636c85ec919b09d41408f5c90ab0a0c1fa48298226254400f89b88fe3072c8e8477597b64e34a064753a77a2de45e3470380e22a4a0e1c1cf03862c5a349c7532595157646f8c0e86b30f341ac44898086333a238c11300f2054c27043fd82ee0c8e1c283e0862716d49468996861b14ec4c042e18a16215464d41c7a56a0b8441480fd0ece23741484187892e19b40ae81c70ef61dd439b879d102e1fc40c391ed08e21a4c78b80eb0e0504260bf82870e561c542448071021109562db83fc8227157408988cc83db0c8c04782548227119408941bf996e4c7c590412f8a5e04bc87c41138aba044c4668313061a01641264113837e07b408988cd00b24b1c660897b0b8a32a46a589b11ae926166a38984931315344c44cdb85124b7a663c147198d33668d081068be317c403a8077139d334e1228bf888ff03ac23f402f806a00bc01e8e3a99a314bc31349e39ed2278a667c05d0101332642183af0d4633241ae842f20f53326217909a90873c1442184371de5210e21a8f3b0fa6210c20f8f3290871d1c40282870bc6210c2178f348d471a8c1cf83a719923c62666c28b0fe9332e093824c999310bc35183a707463cd265dccbb0d460e8c7f44cbb8d460e7c2178fbc90fb10947f146a39e460ebc845842f0d451b062ea840082e74fcc8744021804205ca0f8c32503e10fce29783f2861f032c43e416d861e05b208ec1e10239105e289841685b31b0416c46e98dd232ea18ec0e106390fe61db83f88463017c1184113865e044a5d4cba9098713942614b31812a2cc25f8c05901092b0e0ea84e5267a01e45f849678036259a488c39b12211ff629787fc82e7005c0b943538cf60d4a20bc50b082d0b662fe82d88a2f145c561446f8cda123c2374cc7850a45723aec1ab237a1d72661c01527b532ee33d935e99730acc5bb4cb7838607140e389ca996b30d424e8b02989b313436d86dd1801313662a86e3180901ee03d8fbc8a5714ac7ed85291f7514ae295853720b5312e088916c892b075c24a43f9879a0fe21facf51196a0864732410d87ea043261ccc4b1872165c62648eb874e23aa65acf51196a086c7c24cb5996a3dea232c05908c932d62ed8cb38afe32ae02c87be961b0edc8704acb84ea020a498c931093e126458649319262315a443c4a908cd18b602a898f255e18b23a0c88726fd07c60f88740908b211424c8aca993f01e412641bf837e07e45e58126993b32745c8830315c1) (ReplayFast.packedGroup 6 0xedc92881931576076c60b8455058e321a15ac4d709aa136c640816b15560ad425c9416856b135c26a84db1902318425a827d83ba00d41d083ab1be5083e0ee8035075a0eac71041fb83f600f469941fb806207ec2108dfc83f700c421881dd27ce1eec3eb832f006a135c26a820f27d238020f9c4d709aa37cc69793eb1be10776018843503b9013e6a08df7009e38820eec1dd1b9637042ed80310a7221646c3820d1aa9077610d8d5482e7109c2be403d887200c201ac031006a10e46794035806200d43c087b727ce10846854035806a340401e80a11a1a335468940a1886200c201ac435006300d40509407006a05cc679803127ea33e20b9c437014300d46808031014200d46898d0d0752438c0b9803d235105ce0188533006a344c68683a9123e4fc2050c035086633cc01a803109ae1074685817319f1012617087a125e500d601a80311c1201240508e0081f305fc3e982871029028621287d90ffe0a3c6d14049806a00c470480a10092370407c842f1c0103e61d790e2809300e407c40358062136426a80350a5a012401c83ad27de43ec1a787850fb210940ee8df11c220edc27883f918ca359422a845717b231c415a8ab083bb012401880350a5a0eb41a781dd03e60f242148d2e83e700e429683ad21f61e143ec84250f121d2c3c090d3069e37cc0f990ff04e609f46d890e505964b046d241dd806200d402480390a5a0eb487d87890e961f4c3c287d9084a07740f9c3c91ad9077601c852d075a43ec3c4874b0fa60d3c6af4049866a107c19a81fb006a00c40248df127ee1f043dd874b0fae10946f9843d1a5e1f4c6af4049866a00d401884d709b213541da835d07e60df40ee804918ca0ebc0f98e111ada05cca0041f389b2135425a84b306a101266ae865900924fdc3e087bb0e961f5c212842f086e35b43e98d3a8093115c22a8ddb00a6363c0f980491c2614ec2a682e90cfe15dc21785d10909012626d84d90a860d541ab8cd700924a4a0eec4530dd20ed401a803109b6135c0cc81a1034613640ee8c5f18fe31141d78597095231f47088d6d049211840b98a2903222ae20eec3b506ba136432c83e907d630e40ee844b144628c42cb8a2e88971ab40cc81a30d4a1364225922f18cd112e04f8b2b0b2e2c9a0eec3b5095e42d40ee901086fb0ed426d84d709b213541be8949191631e41f483eb191a28ac2cb809f19220c0c591437d88a60df21f9c7930f1e1d2c3de87d927ee10941f98e110fa610f469b437d89ae135422a8c9908ae0b245644351992a2c942cb809f14590cd60fd8dbb006a00c46aa8335075e371ca0483af1b8e135c0b98d26866b0cd46e293f70f821d2c14190fe866b0f246e393f10fb21ffc1478d9e83f700c401a84db074e360c3d287bd0fb24fdc9f881fb1b8a10746e341fb874e136c6c187a50fb24fc43de93f7085e107c70840f9875a4fba029c4db09b2014a027c08f09b6135c0fd4035809e373c21b8d41085e00d4710817f01f107ee1d293e506f903e621b8d410062107c6bb8e17050e388c9fb404f806214cc0278de703f6385c00e834f1bed007622583cd06b62aac07c84f7003907ee0278de7006214cc1a793f71bee1ef41fc8785281e3882027c039006214cc0fd8e25009e0d946738059066a385c9fb87bd0f0a503c87d8e21073613c4a1f4335a80a00c426b84d5281e0eac3c287d9094605fc9fc404f83f6389401c80310a66136c26b84d909aa145419a8df71c2e11d4710940f07561e043c2878b0fb2013c1a884a319ce01240bf805927f6350223ac4d709aa11d20fdc03903f600c223ac4f108ea313a212c3af27e10fce6b684251acd0f2626b84d508ea13c41db8c68873f104c555437d89ae13541d293e8869f0e8425f93ec841f342470083ab1b8107ee1b190be83e344141a740a1883a37f2018c0311c5d026e6c190cd07e500c66be80a103e2374c68b83ad006237ac1b29031009d00c668b81f11ba602842988e0d00621454107821d1bf6366c04d8e2a8063345c050803109b607ec6fd807527bd07ee0508e0d1eb607ea027c4db09b2013c1b2835085c30e7c1be41f183e238ac29d80a11c1a176c42c81fb841e366a0f8c21d0143383467780e119de028410d8e2b08ca374c1cd8bcb07ea0a0465e40a199de383410d80a11c55076635d82d9053d064603987f10e3605220c7c4d9181613542298c0e831724fca1088b4825f0bdc12640a1a36e1184a1f4089848a028404480e100b22092050c0a10112038402c8079019e05e43b08043191e21a49c28273191e064410d856d1fba3bfc7dd812f1f390286050808900f2063c0ec8fc308ce038403c84c50d66062a0ecc08900f203849188760832314ac795901d03f63f6a0c7c0a100f202240708645031748c449040a18112038402c823d15d1022603c8089048a0bf449f4089848a2d1c11e8bdb0036076403c80cf02f20bf445a86450142062c0c79421036204ec2eb84cb232e10e42dd8437011240fc3258e6f0fba444a0c7cb47047a0bf403c88b50c8a02840c582eb0606076414a818f24e209ba0c7c079116a006c0ec85130a3217d4170823111b21bb40c7816b120a12dc8fa81b7057a2b04480418b83b209240c540a180f20bf445a8645047a2d1c0ec82490142062e4c28989035e4b7a050c0a101ba19e2050c07905fa)) (q (ReplayFast.packedGroup 6 0x5f40bd869110661c7c050804b01ad0f26539859714ed0ef650b82ab14090eae7778f65075a3de21d4d0cf21f102963a487130e86435c1b983a51b3202943aa437d84664eca135c26b266221ca1b1c039006600fc71a435583ba482c7264351a3ea24a21a7c6e30daa23b2188c249158d0bbe09881cb00e60c420e1c1c306aa2c241778afd03860d442308b1685df0b140e1c34f07520d8c1be84e5148e070c17743a9869e291c1618afc869f0df41a791f515f90d3e1be807913ca074c177c2ef16321b7c1a78b0885df091c5848afd049227941be823f15ba01d4177439f8d1215e21becc8316350d8e12289e4869f4f5c1a743558592291a1a8c07913ca0d541a88b1886ab074c1208c6d15b90d4636d807913ca4a8c3f2880d0ad2448c1a7c23b15b90d2610a8f96866b20dc8db42e990a21372170c7271c890b4604f8a42858f1f7c3f287670e3a45ec16842b588022c341ff42af83ba3d2c1428fec814b033c5d180a481cb0ad41f3805901ca09142d18559055e01e412481cd058e0b3660782c315610abe1cd8d5d079e092402c93b9055d0b1e5eb91f518210ad6124823d07790abe36682191f7109f600b89a2846f118c8db423587c243844ca422983fe1872112c23f042f199c42886451189083e2ea80f08413015c1f041fb82661c3421d41f39daa1a3476941dd850221520d5cfc71f7e0d9473c40f58862497421a8663283e15242ed8247078a20fc3a94087a83e1b9c4fa40358a6643ea004c5f50d3a1a6434a81f503e6002403c808709f2188c07a864f006a194421088fe81eb22bc233408780120a2c08681dc801317d414582ed04de0be407a84350d3a002441f8011010e21a207ac0f50bea0a2c176826f00320be40f992df106e1a6434a81ab03820a5c1038233006906ae5bc81a3824e1b0c15740f58bea0a2c176826f002208940f992df035603d426990de81eb1a640d585f505160bb413780f503e64b7c34a81a30d8600c415041a385f21a7400485f505160bb41378011010e007c87281f325be07d401a82970c46318c2f083d7251a245466540098bea0a2c176826f0022021c34e92e505f20c0c0f986990d2a07d40d1819901ee38a448a81fb006a164414b864d00123e4a0fdc5d507aa08d441441a38bea0a2c176826f00224b7c23885f505160bb41378011010e07cc23086c1080200d414b8126833313dc0f4410d81c6037407b40878c4610d434e83c507860a2c34c86950bea07d40f981a3010e13742d7856307fe13dc1768828810f17d434e843507860a2c96f8421010e04340cc801f03bb0bb43fa410d8bea0a2c34e8435078607d434a869903e6068c0ee83c5006a1934176826f03f604341ff8461122a3e4a0fdc26f003226444dd8127082a054c32186ca83e70a2c17692cc83e319141a441dd8d321a540fa81c1052e163430b41a58382081a0d1c651070e21e20d0cfdd04323b4a0ccc5f503ea3c8489b853d0ca1063e14b8555041200642a24007800e44b2089c0072571028600381a480a7001c384404f800e1c2a024c0070d5d00f600387f2806b1a6434a80f0806308dc4bd401d90a221ea004c53909c60de2003c1fb001213c401a81dd09ae135405083ab000e00c40bf84a30faa1f643db878527ce20e402481fb1bce007470b4031801207ec024803d1a560f347ad81131a3e32c410b8d3d08a6504a003c03503ba0eac01e8031009e001c69e8d411072014c3c04007806a07741d584db09ae136426a817f09461f543ed87d90f161c543c2882f09f60d5c003921c822707ec0048049079a114c16640a1807a34ec0ee80350062108470893e70f7a1e1441c8e2080a71e2c029925d1a3d013e0ee8529006a00e41b181f106650126050827d007a00d40188049084207ca024c0a1007a00d40ee80390092013a004c4d709aa002462784db190207ec356819903461a9408983e707ca063a089c4d709aa002462781dd006a31a41d5811303f6135c26a84db001232041e681dd006210c426b84d509b2322c6ef836306ca387466f845717e1044e26b84d5001231a4050827c8013028408984d5001208a410781a105d1083e12484d5041e28920d0c0350452135404f8c3d09b2135401a809f18ca06640d081a308ae2ac4170817f032108a600485c5022600f40fd81dd006a136c26b84d909aa0f9458f82b5058e20e411487810a061edc2058d3702fe3842163c00903f60f941cf40098226135400482c705d3083c58b42c7858e07ec03c8009007a00d426a820f156230f4170817f01c201dc65842e1807a077469d8105197a35b2004c2c7019e044c0fd803503ba00e426d84d507360f9c58f8c85056a14bc004922d048a305c1cf84db09aa044c58f86a902ce4a2c5f9400989b613540898b1f155600f401a81dd007200c430084d709b20e7c41c81670f021e245f984550f6e1c5464380090f1a286c206817f1a6d0b1e0fd840103ba07ec19783c3070a0ffa15ac03d006a35040bf8e208227044c26581fb056a044c1f383e503ba0cbc35684d70332068c35284d507860e14627818f992e48bc5194113856a00f426b819903461a9426a80a1232e083c634816b24a2044c0c98ab1144a076c0c783170ef61c7c3f88c3c856b136c26b84d5190212d415a84db09aa083c63042b5856a135c26a84db190205ac555803d03f6) (ReplayFast.packedGroup 6 0x73c17f81f391660b142ae41cf808a23d20e6c679032a3a0207bcd1d063a357475085090a7a220410440db8baa174c2db85b30cf229d44124045886e10d406d80131b02223c217841f08c6212407b8a69172601dc0228ecd1ce63b5472d8e4103e64dda07bc0db08c6156422f832f05e2073417f81cf23ea30f46398ab10dae0c5c07b8776839f07346078bf91526305459e87e301ef1e6403b837081b70ac423191b705620ab421b8435039e47d42318d1d0a0e143c428804307460a4421e8455083e142c21786b500960214a0680db01be0d8c07b8481046e21fc16e423798163024246834520e5073e15682b108c6115468e850f008601ac21a86b5086e012c197823727fe21245d08a6917262e9c0e793070fc61e641b58345173e503447042ad88be0ac42318435086e0ab45d291b710910ab6158845508be31942318ab11a3a141c287843510a2010c1d18c73187a01ac35a843700960cbc148823727fe31bc36982f1039a303c18b82ad0eee2f643cc826106d62eac1a28c60846f08dc158c43508be10dc21784630562112c17882cc889721449ed82f123ea0a4412781cd182a2cf43ef876705fa0b940e192a917c510f68fa82f117f10ac622f8437086a118c1588b9306aa17c461e91f519a50ac621b843508be10bc231885127b6107c1588355087a09144a08077158a2ac221ec437086a117c23182b10be20d52158cba514d247d45c1887f05622dda214c5970e69109e14282831e9d10968b986490be5105675684f1137d104637685f6881f09e477c43918d7621dc14f828912fd00fe1c8803f006e3c521c8c6c71f750d8e1a085090722077c242405d80ba00b421b840e805b0d8c6878e6d005a3bea02ec05d14e2103a02ec40f02a2021420784391e6e016402e86b52819103e2318e33236e2ee2206c5b70b6616d447793328817191432d4143893a050a1fcc6d7106a1d6a0dac3b51ab903d607a81b48413017410443f787fe10041c483e087e7172488e8af687af2b0c1738b008747142430c853f085e330a0a1c19b0286387a1bfc3d51f5d0d767ac829101a1065629d9176831b0ffc0ca8400831306240c680e6861b194ca17421d93e22e345a19435171507ee8a184268027176c009413f8af205ca009c57f08be004a099c6e50a19004e2ac853b0afe0c3442c83410026248c31f800f1aba1004072892f072e44543d380790022003468e93a9048a198c217841f0cca11540b3850d026604fc266824f131e07ec30883510ab907ee0fd861112620ebc03b899b1c6907ee99e81fb1536237c30841fba3ea23e48bc8a5f0a3e2b320a2c6dd0dae329a099c0e301ba117c0738d5d0d720fda084ca1f058a2822083c70f105503be45a893b127d03b635190b0814b03c4051c2d50a39012e21783d7083e012c05190ad014a122476d40a5843a3f92051c04b07ae028c02a840d2729028e1eb8437014a012c21a8443091203bc0518f39043a3922051c4350096107c052843707ae110c24480ef1c66115c2298109028a07ec04783a508d6041c1fa80ed01d605fc58e813318762abc38680730145041e23583a5011e178c083840b0f761e8c1bf83c71aba3de20fdc21d211d051621a804b014a10dc221848907ae03bc084835d043a4282084ce631dd20a1c07585e30fda1822083c5e301d60424a2140ef9c661c447838fef1e9e39e47f9817f01d6178c20787c10f721eec39587150dfa1e8c3eb8609020e05140778fd306ba3f72077c08f074a11ac07780a306fe1294251850100e6181c8e2857081db3cf41fa817f03860e94852835d212502960258feb07ae086c858404b89120f5c2178437086a0e8c05280ed0096426c7ec821d1d9d012e0258f2b1dfe0874720404b9c66012c296868d03f63d1c37d859f1f3907ee34693771cb608747bb404b9fbe0fd4025901e81db02941d184371c660f5c217843506ba0fe41e384b707e603b41fa80eb02fe07ec8488fd5043a3b2a076c3430a5a1a34076841126ee3dbc10e8e58882339c47a289c11fa10fce1a1882307e63bf40768f0887e70fcc725821d1e750fce411834301da109479140ed8d1a178c2c3846b15ca1e9486b88050f7a1f643fd8de30822102c25084a50b3218cc07681c920e102962178437083e10d40528f311efa42ac84a8fe10fa60d741fc874321120f1c6a440a5868610d420f8437085e0f5c1f983a3082a0294214835d1f9a087476144299ee63f5c07c9098814b10d420f8437068610bc1eb83f3014a3f5c10e8ecc814b10d420f843707460d0c21783d707e6105404785870a4e38cc0528fe713721a341fc83c707021ea43d290d70e2a1f643fd80a3094e033c27284010b8a16621fcc7f91ab9029610e8edd07f239743e985c5014a3a4a20acf01043a390a1d1c3d7082a0d0c66483a3075e109477e835d1dfd10961bd821d0aae39041e68e3e882b0d0c1eb8cc9085e2f541d38415043a3b3c1ae8ec4882b3f641ae8fce881b3474283882c87331bc41cc43f984ba200c244874b0fa639721f9cfe319923ccc7bf90a701f242ba1ebc53b0a96223c2be800d08aa2dca002c00509dd0f561418aca877b2f4c1de420b883e120a050c7130e5205fc1d78cd88097382c3c880eb064a1624298808d006e07dc89d9203041609443a1874901661b4c8698e030e264b04961866f02fe))) (q (q (ReplayFast.packedGroup 6 0x416a003c0071eca3eec01b8531050607dc3a2874f051e10cc82c40079f7614c42c48037011a0a1c89d838902f605f400387d30e8a1d3c147841d20b1001e7dd87d30e8e20143a187b70e961d2414381eb1b7e0c7c82b85e3104203ac8748db30e7a002c307866d0da218c42d6812d016e001a1c4cfbb050e1f4c3a2874f051e416401b87490e5243bc20e905682b302340ac822686bb2e3c939919a86a7127c16e431d875a40ea188c28104ea3d7a14fd0a70026425214ec27109ae03dc14e821b1cf20ebc398429d9dca0ebc2178ede84e303dc0ffc24908ca2f0445c41f1879206f20d5c1ab155907665ee82ab1835066605a85a921b2478a088c1110d7d04ee12393bc818f15342be8029818e363422f82ff05f2031c18182ed0bb6363409d8233047a1b942a6823108020ffc1a984c922d6118c49f819903fe04e401440c7818e0be417f899908c6175a09dc50b0dca2dfc7929187003209c2087c6451e49031e00a896f002a32cc00a857f0dca0c0c0638055210e2f6c88080670aa221ec17c8459047a0bfc09e857f08ba07a40ec40c7821e006400a82ff0afe19740d782ed261a09bc4c4822b018e3b02087cec116fe08ac98680c78432451a00ac2ff018e15342ed80150ba6091c373823f021e45dc29d8f711e4a2dfc09d8019002e13e4176851d053e45ac2648395131a23d2087c0c7047e3c9400d81f0802b006c00a91e10b62043a0b9cb7f09f2005c4ba40c78036174c1cf8249024e233c18885d3063a006c14e86e7018e143422b841a818f031c29d81271796174c18e844105fe174c34d80c70622174c00d829d0a0e049c12488cf02e609c6176826e82e745cc2c140c78bb61b9c0b980c70d2e0f142328e80818f1b9c0b986970d76174c18e824900360a742ed8389024e20fc24289ff119e2de40638271109232e41ae438988ca073218ec6e70a7227dc087c01b0d12043a00ac01523c10a7628985190a161834662429983a64b5c35b8866846f1a8435385cc83572a443478a888253255448d407d88ce012c967402992de0f0c7ad936f07120f8c65981af0ca6006c0528029083650848c180470252175c48280fd23ea08dc18e837f07aa29ac0d582791f5a01f47cc42379f022e3453286df10cd037e06f8b991d45037e1b28369206502562d486df24e9008e0118ead010a05447b580952312323c10d8cbd20b50256140918881274fec0a8822e80473ab414c809300460a741cd83bf078a025406f8079003620949dd92dd046e0df44ba832d0745025604a800308f244dc196843307450a76647829d1d5a0a64049802300f20e4c1ca93330b1e0cb41d1837710490e4e03c81bd2312033c10d82bd0c690a7603c92dd1d59024e14c845f048a024a14cc0791d5a4edca0685b90b7a185414e40939d5a008c06f807908a6258c1e584a1107e413c2798887086210cc46d893907260d742fd829901250f2e4b18079079613ee16481bc879720fc81e84310caa428a14ec2451d5a008c412807925ba0df4a06823d14ea14441e588a52779008e01180790539008e8c4807908ce09240678ead1f86008c6b2813d21e6235c1be85fb03ba20fc1e2940d1662247431a44f997b60c4a0f2c44b2579077e03c845f09f2077c65f81cc83bf117c12284a100f2117c12288b50492117c2bf80dd09f208f444b84f507d610bc21b8435048a07941488297052a039c27d858d03bd13ee03c91b7096e01e412484d70d8a24943fb83af0ada3fba27cc24908be15fc315882489c719e442c8e808313062411744db85fe136603c82451169135e579821b0432391a26ac8431e71134e24f8718898b4e7c57b44bf9fba4e4c82e440f87aa4b52041c0830506103a25acb3f161512ce95e833f089512be4aa81a48853071404f8428894f471c9769206894b118417e8b8b08c60afc61744a391923172250c07927790fee55f84a087a70f4c1fd44a19c8a26cc77044959ee245dc5e2886b0d8908e60568238891349bc5bc4425884a0a820eac1d503a6285a226c3cd0785030e2db80c287731a341dc418f8d66063a0d6c6bb089900862c681ac801f003c01041458dc20512099c61b026509f6006827c882f148420b448595d615fa23ac1b30ab511c600d8c4a8127024c420444d8d661132235c6e51205112e09b8846887b097c14d433f867e0a5c052440f84f20a147a143499e8e086c7bb43018602086c1a4427784ee086c10a8f3e84ef3d341068f5281070fd413b8082874746248518f6b04364bac82d436383a631aa1a2c2490f7d06a60d481b912c90c761ea840f1e110c0645b8ff085bb24ac8e442cda746182a158cf81235907ce36a92a2837b06f40f98a9323ea2ac20f9c2f105be2a2c0f98ab7037a2ac453484ed05ee070a156c0b103d906f60de8aa2846f4b7418041bd839e08dc4e782f7038642e40de8ab303e62adc369823b27ae297211bc237048a2a4a11bc315039d07ce17c82ff10d106f612393bd037a21a447486450c42239a0dec1bd039f117c9de41bd95262ac42e981cf0cba06f20e7ca93058a2ad20dec5730aea1bac44a81bd01e219fc422917881ef03dc1238461008a4ef207bc0db049201142178247039e11940218341010a02045e0850902a6209445384d31aba177410480f7216a07ca0e7c247008a4ef40228247039a10bc00984b7092a) (ReplayFast.packedGroup 6 0x390400f8ed281470cbc005406980d23e7204bc42f000d022619791310a5e14a407a90a080d300e46b9404b97b6209200fce91011a0c72007c089012e091403c893f0c8a02f4007804b0146199a007c00f00f2091400f809710d201a4218883a817b003c03c8245003e025c4348069011203843328ae680d3025c12280790bae007c0ca8d5d120a022411e800f01c20f3405e86610cca2a94060843310da0a1403440bd803e06546ae83cf079a022404b824500f224fc322800f01c2028c06084310ccd028e03c8097048a24fc07180dd0112137409c823d01ea028c8c34089812e136200fc01f048a025c03c84551169007e11e80e301ba007c1228097001e0654070807908ce022407284b1017a0c1434182db04ce44840b3816d04da04b420540e5849205c40d78923003e065403c84670cba039433280f10d0a022411e80e3048a025c16b82d5028505c6044807907ce0e6c07180dd003e091404b800f01c2033c0168171089e0c14165834d0bad05c6044801f048a025c18281b105a601e412280970315050e4c288bc827f144c2a68bae8183175c4df8868803f136c30d8245012e01e445a813f0606025c0ca86e505da007c0258d5d10ea030433b80e3047a25948c3413f80f2091404b893e824323cc5c0401f82661b9404b800f00f20f9c26482431ca2007c09081ba825b108c023409785fe025a086d3730b91025e11e809681b34d2461b409781b247d404b40d985fa01e40ca8245267a036404b800f01c204fc2d582e502861bfc09683e7021a12742d586df09d6292c3ef82150ada1d643208bfa825b2f8c0e1812d0379050e03c8aa10a362c8209fc2fd00f20654122933d01b2025c00780e115b62d6c52c812d05ca2d32096d27d0fc2205c892849d08da19bc1a3917d229a16540178764821b290c56d851b15f5036604b824901b2091425682fd00f2065499e812d09d61f848928a8122f230d454e8b03039e050c43380fd0c420434148412d80f2092465a82c31232293a086c24f04be12b427791f50fbe30d45818be90ece4aa206cc245049201e44924097848a0bf40ca8079012e03640868c310da604b41f38c0f0b2e30c45808c0f093e4cf431082e5038e2f9a096c195021a305c04b8c310da601e454d823d16aa203c600856d00ee448c40588070f321d648e6864118ee307a086c195021a01e41618ad0821b025c17e8079032a4cf409682c3149a0d4c086412d812e0bf42cb82c3021b065403c8a4d037a471c1f38779154e222c55d40d980f206544504097832a09246168249032a01e41618acc801f10dc007404b81ca1ad2022cad123ea2a82007c435001e09cc1248083021a0114072857f0cca19740524045886a003c04181f501c603741228273008a0eec1da83e7032a01e419d80d91322025c073804b05a6022418240d9801e09cc493404ba2d611ac98a400f81c238cc122823d001e04fc17e82ff05ca0924022846901b209141dd80e1009647d444284b681b314ec2bf866501b1012e234824503be01141dd83b5032a038403c80cf00962a6c6008b0100ee4e4473a82e11d89012e1228079032a4cf423481df0492033c025874119462cd41fc84a719ca14b4475404b848a01e40ca933d08d2077c02283e70492012c8f886e10ef61de439b879d101a1734292856d0abe0cac0b2826902e22d745f68aa70cea25c44b983f922fe164c9a8812d04461da209fc19500f209244448069176e2e5c5c58b450ada147a034c079049247d45c68a6511c62e02007c045048a0eec1da819500f2003c034875f0cf6372497b843527b501a603c8a6f05862e22007c23d05fa0bfc1728435048a003c1248bb10cca1ac40ef804507760ed41cd819501c201e4067841f090212dc26b832b0e8201442b680771cee2e8c128400f81c6037402280e11c66092419c813f00d2005c007891b01b207aa09fc41f008a0ce41dd83b50d761b0c24084af027e07aa034c0450672038c0708e33049201a406c81fb130207ae02281df0d920eec1cd819501c2092406781ea83f701140ef82490672036436483bb07ce0e6c0ca80e1019e14448a185c303d7486c2b0837b06561d04916856d0d1a12d206cc1fb0af501a620f804506720cec06e83bb076a0384124816f090606c406c80690af5036602283bb076a107c24181b1082e0f9c0ca807901b2199c4c888c683bf038412481df12de4ea20efc0e103be3b9410c8fee83bf038410d821f1cf1073e03c82492756300a0e6c3db1f05012e2d485ab16cd01160ca8d5d0182004c0708079009610d421b8245039e011435a8851125e0734071823d1276191409c841f085e12dc0ef829105fa0b94127891106a24d9c58041df92820094175876d286242d20e7c0e1032a004c03c807d039b3e4c11e8896832b09141f88079039e092459d83f103be065412283eb01c201e422f882b132210520cac45f048a01e4362417d8b4203d481f417b8d464bba05bc073053100de21b80068017001c00580431892001c05b800b8016001c33c8e81047e25ba005c007006e002a05bc465104900de2328c511049002e0038e81001619e44c48f250c8a0732005c01b0cf214ec2a68b7f1e4a003400c8297006e310c0054037852e14ec42c85d30bb20292005c379032a19942c683c0800f404c82e8f15000e417c7dd80f50436)) (q (ReplayFast.packedGroup 6 0x6ae00f8a168347007c5054195803e28620c5c01f13f1060e00f89d482fb007c50841738fde244a0b6c45517f9050e19d8046827304e410982191e7d04e64c38e4c80d33e4c07a813900d239ea09cc219273904461888450810b007c042410f821e262206fc0df205a408c1b38e9c8193006c46140ab848e007c09c8a09000202ac1f48bfb016a04242308a9100e2035c38b8759010a176c7c981f9022102ae12381430272007c5048c0101562a445d480c88287091c0a140c980e20c0c60386d523a6007c0648a088157007c09c83d715f628240008a9100e202ac57b910717f20f945fd40ab82722a4457d8c0100021c743f2927d25b2301c60285db01560af45c0416785862a9a09cc31502ce005c09c91f50dd605b40b8866708be0d820b8c5db000105b622f82b9154d059e18a814388c6005a09cc3150c8a005a09ac0ad033e2f0a096c3ef000104260e981cb1802118454840e59de2051c722400f801e100203cc07908be039203cc12d18a60b8c601813518b604244bb89790c7601e209ac2e305f2300a096c01f143900860c78020824706ac52240978ed6448a001c00309c101661a282eb10ca0bf41248059047e079453a8513119e09ba02cc86505fa092402c8137119e122202cc2471125012e0ec82b3058a2f22020c4c904f500fe1f2910c806b35740004033849248a2003c01f0f7d000609680070b8a00cc01f80f500963f7402c8fd91ce63f7c000825d10021e1c01a800a8067010401f80971e8e00dc197893d1ce600cc7ee85c50271025e09a8123025a03d42e280411f3a3f7c2c4852d0b3620043c390f1012d04d609a8fdd0083010404b4135822e0eb404b412d800e012c7ed4007800e012e020800a800f002c01f8e73022e001c2e28369026a3e72003cfdd2412012c00382491782084480041238016012e7ee8041807e19e402080f5065e00fc11f81171daa048c83c8bdb1651010601f823f022e049c5bf80190082012c1d681a080971804093939304e60f542e985d9067d010611f832f007e049c5ed8601022e41dc98688c0807f012c5e580410096119401f8007025a171465e8142825b012c07a8848808309240258085028232ac7b88ea108ca00fc00380f5022e0e6ca1283ad1e5a20fca15839525060e5c2da93cb212e11a402083ab050e11fa025c00b025a08fc197804b0045050e7ee813993623e72096c117025a04e41979425043650a209cc12d03fe001a096c5c5022e04b401c800a825b002c9a683330f061d3c09690f92142086c7ee412d9f3a086c80e41238b8a429476a8135203d045e08b81231e5d045e77f828300163bfc096832f02721d243c3861f107e10747938821022d04e60058eff0a6e0cbc01f81f68247048c77f412d825a05045f88f2b04363bfa096ce4104323bfa091c0f504363caa08bc4331ddd042617b8b0e81cb316423082c9155101e616f8bee80571b1423086c5178a00ac00b822b133e0b9409b8af505fe01e42bf84d723ea09a447e8109071a05944968935180a2f842f786030b2a50cc3b780e18b4e3ca2015c06b00560bf43628079002e03946028a0918062fec07091aa81cb1b1403c801702464cec0e883170ef61c7c88388a880571b1423086c508ae170406586c500f2005c5e2832907be00ac2004017802e0b140968c5501ca092403580170246131c3f2871d0efe08fc5af40e5825a005c5e286c5026e2bd44cc82ff058a31540728c5c802f1b1423086c5178a050c00b80550652049a00bc249141230040e98017189a30140a184ef0fca1c743f087ab224a1f8c3e28bfd178a1b144cc813907ca228c2da816715f6045c03580d7019302cc06441678c66074c04f849b15ee035410f80ad033a067c32b83e10306111c1b980eb198e0ec20a1c4570d8904e65fd82491412074c2778a6d0fbe084c3ac81118c82032611f8b4e805326ac7e1401782722f1436289990036125429c853b000e005c8b980c9051204444514017978a1b144cc823f003612547b880170a720a5c1ce40178a7614e417e8b79176a0f645bf8029002e13e4149817305120e540f1898d112104e65e286c5026e266412488ad05fe2de45da86791d420c9c02d8bc10bbe11c400380c90de20bf41458891022350ac49e85e7075503264cc800704e60e6c9c985c5097e3e742c4803f0ff900ae5e28999073609cc09b80790192044409c85c507ca4f2c0158043000e12fc9c98b2d0ff904e64cc82e513322f1409c8c9f00f225f417e80cb026e032408888cf1d420ff419a41118b82509a064cbc5133204e403c80c9049a2f144cc81390286059c83a801b040243841c392fd06f1032600d83e50b6a4a041ef80c90221059e2bf83e50625050e7c981270afd04e603c89910652015409c827d0192068a09cc05506be154c5bc412d88c21b12091c2c5143d03965d68b1081c7046453c40e1838a074457d40dd88ee1342067c1230f5e0da482440c1813e2b8a05ec23f112d01a61068e88803f003c005832f003e01ac067817d1d02502c05e821900d102f6005832f00d6232a034ceff1fba4a6c03440599dfe3f741d78fd8803f003c005801f017a0cbc03c92dd047a0e6c02c800f0a0a209402d82070eea365a05ec01f00b20cbc0078079019e0914412852b06ee502c1a48023206e1e2438a88612726207200fc00f019e) (ReplayFast.packedGroup 6 0x4d20a1c3e5000104d60a18b8081d30ccc00a8a65170200041f48b8505de114c5c3401588c200545c8833317160eac04c8ae11702000493e87e50e3a03a41f28bbd170903a604c8ae1171600545c88b81170649f43f2871d01d10056230809915c22e045c58333002a0004068900b0fca1c740748b8307ca2e1405a836281d30ccc03a8af681332e041998075043a0ccc5c58099075613bc0748b85171a51340598b430b821f7c3e580ad026a0a9c41b816902d6409c1a183e106e62d4c18181b6843b04d400083e501d22e1209ac21d026a0ccc10e80b5170a02cc5a185c1015a0eac5c58b8d001e0f7c1a19195191108765c580990756474c1994143971602641998a6525461f9438e87f1026b0ccc059823f168501ae5c08b8b066600540688099171a15a410e806b14ca0c0c0398053016d01ae0358457170d01ae13f8b8917022e2c199801501a22e342b4881f20161f9440685c90a5a0eac9be85a30d560ac45c282370e3a1f8489287df0f961f8c3e2868700d60c0c5708d4f07d901ae5c68b8b0666050c0698e27026a01ac570800f054f498457a427f97022e2c199801501a22e342b483ab26fa168c355900b0fca20341588b85043a1f8c3e2809904fe46bc0a18a65033e115c5c39071026a0d0c0c6427f971a0ccc13f830308a611845708b8714ca027c5c181a702662e045c2936d01a109fe5c5813301a209fc57082a7234a43045328701170d09fe09980d107562e2c5c68333013e09fc5c182ad170a0e145c090e10ad20872156c5a926fa2e0213fcb8101df2e342b680ee82572e2c19986df07564f5a077cb8b06662e341a186df075601d48ec40e997160264536833281330ccc36d86d501a205645c84053847e2b845328b8d00a61b7c96c927d113a03445c881331711014e3f2871d0666139453280d30132014c182409981d222d2029c333172212745c6919b0fbe1eb40b9809f170602645c48053252d026619984b11012173c5cd8b8480a72e345c88333093a466c3ef87cb01fe040c0b98b89240e0ccc8cd87e50e3a23dc038923b220e0ab2027c49d23361f8440b91250fbe1d9c3f586d506124ad4954815b243219bc3b780990d221794095804f01de014a0c5c023082a21b432584f1038605fc067415985fe0052077c0b102b10056231801508be062c8fa8904802b117c00a80e9057209fa01cc45f01d1005627291f504fe062c039814100720c0c0b980e904e6186c163801501dd09fe0c5814101d209cc482418b8316118c54d418b80720c0c0b980e905da118c30d8085150e01d4099815b0316124427493590fbe1f8404f8767224a06f488c8185099209fc77142c7820a02dc36f84550266308461381310e5a009a0c5c463153100e618181730d0e0bb40c582f515f607ac57c838116064f743f2880d0e3a1f8c3cc80750ada4d940698371046e14bc1d680390b3e0b1a1c0c18b06060bd457d81eb02e6186c00a823f15b602cc03a80d70e3a1f94274848b08d50bd68fa818b860603a4580846305722932074c2ff05f203a4231890481d30bfc17c841706060bb430d868705ea03a49ed848b22f20ccc5bd9359013e132444d40e982e619a433d818b092205748bc88fb066623dc5bd807509d2381416387df0fc21f9404f8099013a1d9c3e591250e3a0b3c239818501ae441c074858b070202c492542f5993a0bd4111418b83160bd45c444178606186c372889f15c62e5c24584910d3e19ec5ca440b86a6003c1da90e0880304dc24443918d620e42084c1d10211063e361818e803b1bac00e4191839606421c8c6bd07210ffe38181a287b306cc1ec43ef8bba0002107c5dd041d02862cd80a1100102ee05d83ee87af165c54e4143a8961602092c125028505ce1738ac302e60f5a1fec31b01490fe618d8233067d0fde23088b48617047c7ab414f826e109428b814f130210e4286404f861602cc02743f1955a01c413342b18b5209620b9c1d103b100ee01d81728037006c2e5401f803e0ac20eac01f03a90f4e00f83d28127007c04943ef803e0fda1ebc01f07ad087600f821c856b007c15a418d803e0632097c01f025d0fae00f88dc829b007c0a643e7803e20a20dfc01f037d0f6e00f86c084ab007c12a43d980361d721e7c01f13c50f2e00d8bb28793007c46740cd803e03321e0c01f17510efe00f8b38877b007c26143b1803e2cba08ac01b02290eae00f843e8747007c484439f803e0ef21cbc01f14f90e5600f85f08727007c8b4438d803e243a1c4c01b10f10dee00d891686f3007c75043778036220a173c01f05cd0da600f935c86c3007c8a8435f803e431a126c01f04990d4e00f83fe83d3007c0f44351803e27621a6c01f109d0d2600f884c868f007c431433b803e217a19ac01f14010cce00f89f0863f007c4f9431d803e27ea188c01f138d0b8e00f8a0685c3007c4e442cb80360de2159c01f13d50a6600f89ec850f007c4e8427d803e283213dc01f13b909b600f8a3684d3007c5044267803e288212fc01f1399097600f8a3484a3007c50a4249803e289a122c01f13f9090e00f89c4847b007c4f74223803e277a10ac01f13ad084600f89d283ff007c4ed41fb803e28ea0fac01f140507ae00f89e083c7007c4e141df803e27a20ecc01f13cd073e00f8a38838f007c4e541bb803e283a0d8c01f1425)))) (q (q (q (ReplayFast.packedGroup 6 0x4b4006c00d004a00740938031006a2ccc07b800107b602ac00d89ab078e171411a8b750c96216c6c190d701361fec758852521f9006e000800d004a0074018803507b60e54019801b07c100ce01289ab024d00c600e824708c203a416181bc803b0034018801d131a05ea018c00100260034018801d843e0094000800d0d9a004c3fb80c51cf1003601281271356003400e85db0625003611f80010bba00740128043024e26ac03d800d07324434019807d086202ac09382170fba005440c407d85fa0bfc219843101ba0a4414b820e801b1bcc120800d006501ee00e8025008616fc1cc85c5048e03a48fa8c3d10b60adc01689a88087010c217801d004a3e4c1cc85b501c600042ee80bd086a0ba403e404381ee00741cc8025086e10bc26b84b7075e07340bf8247053a059403a81d923ea07aa010c077038d007601a845f006a1184012801d024e155c01a8171047e010c05584150275007601a824702e2118400e802101560a74329807507190086061810e803b00d40b8810f081a0004378807b086e13dc21a8291003a236c0ba8020803b10d42ce801d053a03b41c9410f804a049a079c55514e9030e11f804280f700d4123846108be22d2021c205137a080a019c8c5135a080a012c0c3006600d402c802500860214000823f0bba176c2da807b17b6079495e8a75052e144423a80f31f72086c0bd40f387a220da078c49b0989030e1a280330186091c07440c3a3ea0b14638408188ae021202bc0b101ad009666783c9004a0f2c0198034804b091c0408057010a20dc040805b0066030c176817505a60b944d08025114d030e040805b07920d1404280c30802224a061c081006600d407883c906f205dc1c7815700b6030c1a2808505fe03cc666844b178e2f7c472839f069e3c4a079c033006a16d4667808100ae0f7c2ee827100b60de41e480850a7e0dec2a2839c81e316d410440ed80ee01d40ff401591a60052062ce35074e39c2060ca9b094a2c02023c17320a20f0201bc4610109004613985f313490036006812b006e00440608084802303b411d86ef0c8a000400880370cf206bc07a82df05e20c648c383e712ca011c96f80c5130a196a076c00d006e0b7c17880c108ce08ec5b440c185e20b7c0f0813702aa0f24200823b063607941be833e81470eb408b4011801a04ac051400d85e2003412380110372092c14d82a10afe17e416f826f07923e4a018c42f01d900460f3800d12ba047412382df026a13343fa8965035e1042006c24703ce1bd401b82f101820a5400881b325be0b4c89782d90a26142c2ff85f5046606940978981001a0d04078401183ce0bc40608295052e1bd401b80e7006208c435e82d50a0e144405290e505f2004442e834108be2564078c4a908810306123823b0182043c2bf40c1806e079c11d813d010a0be417b82f101e2015412380f3031601e4060811109ae05a40e18597162505a60b482bd037905a604f859704cd030626b8b9301820c7a09ec13703ca0552079c2f904760bc412386f5006e314421a8f570106461c00f894d1dca50bc0f840f183ce1bd417880efa1ea04f432780ef05aa17f4382898b16d103be87a813d0c9e03c4018855105a64dba01bc0370c9e04f487a8fc301e603bc37a81e707220a2401883f905a62da2077c03708aa00dc7e1823b17b6115c46b4037848e00dc22f82f1006e1184219857f086e02144c180ef128904d62bf80851f2500de007813508c6021401b832f086610e441f83951ce6096c76a4135801e00dc197857f026a008c2338433023e20fc62082bf172504d6233805503c22de48b981ad0bf2336a095c247001d03b635184d501da0e9484740ef937e20ec1ac883e81d303a40de8461013103a61648c1308be02660748463013103a660781a317f2304c03a836301d202cc63d40e98346303c5fc900b0fca1c740e980d701662d4436d8a6d1812304400793e3232902669de83ff037a068c60781d317f2056460a86d503e629b43f28c090e3a035c0598b51047e2fe46078c11001e19f4946405381de014a035c3730129014e5c5833301322b840e280e9171a014c2d480b5170201ac5c8849d26b638b41b3873881df014c0748b8d0b520ccc05a80ef172211845328b8102b2184c06840ef80a603a45c6833301322b840e286d30bda2e0204cc09908be2e2c199805301d22e3422a8b87206a2e0204cc09914ca014c0748b8d0b520ccc05a80d10c262e02029cb85026a03a45c68333170205645c8805301322b842308b8b01de04ac93e8b430fbe4a3487087cb031a0dcc9038b8880a72e040748b8d0ada0ccc5c08a6500e603a45c6815917221b4c0b4879b101a448c5a1845f171602dc8d7944d0b920dc402980af0b2a165c0bc862682d30ccc5c080e9171a05645c886d30fca4a8c22f8b8a826b2e1445a8b8102d203a409a8b87036e4a3422d80ee836f0ccc04c8ae1038a2e040b480d101d22e3422d8b8b26fa1a9c0db413597020344221816901d22e342b483330afe224c03a821d026a06dc4088236843b4a341948ed0836f026457080cb0b8203a45c68b810db211845c580ef031a0f845c483730ead04d6199809915c207140748b8d0fce4c1c09a416981a203a45c68333168616ac1988a6501322b840e2937d026b11845c5409988c20262074c01501d2) (ReplayFast.packedGroup 6 0x2c1493e87e1102e1f7c3b3849d0dbe08ac06c84b1020a2fac276876f08da19bc4a882cf044e16543498690820b025461b8073185e01ac582849d0356018c40485cf18360dcc1ae40d9812a30dc0d5806300e630bc0358b0524fa1f843d5849d0192026406c8429013e0ecc5f5811706e61a0c17282db1aba09548ee833f131d01ae031807300d6026404a8c37185e07543b887e1102e1264175936917d501ae25c816b00c601cc61786df035601ac60d83850b0a209c0b786bb0d7a100c20983d907c2308c1a1805525461f8c3e2863d088a2f3c0988b79153d01ae25c816b00e630bc0d5806300d6120c2098c23206a3012035c063035601cc0358c2e812b0bfc04a81ab16b202cc03185ab00e630bc36f81d50349025645a809508ae308a04ac073185e06ac0318443012a301481a830f183502560828073185e06ac0318373070a025460d410580e630bc04c8303160a0bb403186df0356101c5f540738356018c0ba8beb0332304c0ad8b05085230dc17f815b160a014c0d581991826027c0e2815708a611846118a9f026204140c087330e5e3014039814882b70bf41fb415782ea2fac0ad8b0508c22a7c0ab819b033a06ac602834b01fa06420ccc461153e069c60d819903560bbc60241a5a45e30120ccc453184505d617681a502ea1a0c2558199090d0696176806301b230dc0d58c1305d62c142698811023e17220ccc37300c630dc36981ab034e306c08f8198834716ac2f5418d844e0bc40bd418b9ef2425c85089c11da5024e0388092829f05dc2b7814e82f708ac06d417782d2315c0bb8461155905de0a08b2105e20af45ce416982d20fc41338079289a02cc5b0823b04ad05a6231816882e30f0c1c280cc82d3099c03c8c5d20161b7c0e99213058a2d8411d8c06802b132c00a40018002102a03cc00100f1055600081f0829f0004251414580020f4a0a1c00109c504f600082cc8177000405d413b80020512002c001000904d600082b4825f00040c6412d800204ba095c00107d5049e000896e823f0004496411d800225aa088c0011299043e00081ae820f000449240fb80024b9a07bc001095903b600092f081c700041b040df800215fa06ec0010af5036e000824c819b00041a940c980021bda063c00106a103160008aee818700045be40bd80022a3a055c00116ad02960008c1881430004569409b80022b32049c00104b9021e000825081030004122407d80022c0a03dc00114e5018e0008c3280bf00045db405b800230b202cc00117d101460008a4e80970004613404380022dba020c001039d00fe0008bbe806b000465040338002254a017c00112ad00b6000890a80530004486401d80022a72007c001001d006e0008c748033000456a4017800230d200ad19d0785003600083d7154100060b88015003a006c006801900020f9412382ff05fa05cc00b8bdf073e0d3c2778075073e1f9438e91070095009619584b68033006401282fd00290096123802d010a04dc014832907920de40128015003a003400b802f07ca00cc21e823f019a264c41b4033805a00cc11f80f2806700940168029010a0ca400e8017005e177400a88bf047e016c00684b1123500be04288ad004631445bc402d805a00740128247002e000400a8273001a0e6c2e283bb10b610cc436802f135100a60128029083a3592012c025010a00340198c5116f222b41da80428067009411f8081002a02142258137064e41d41e4828b0512499429f800d078a17741e1838b08f60e22016c00d02862642012c01b003a005425b8025015600cc4c88273001a0e6c2e28035005a39bc42d89b505e500d600d801d002a12dc01280010066264400683b5048e041c00a811f22c2082a019c00d07ca496401f4025935e0b141648c930616014200cc2ff002b08fc00c8033004a0a5414b8015003a006c0068bdb08ce4ba4463936f078a21dc10740258032005400e801b21ea119a00cc015003a24da00ac247047e0fbc02c8025006600740068019002a03d421c84350862094c4ac8421007e45841e182070b8e292200ac17100020fbc02c802500320c1411f803317b600742ea8041002a020c21b80351331010619f82d504ca231200cc01d11260fbc11f805f05da1a1c0198bdb00b200940a0801d003600340a780c900821aec34a8bb5018e22ac05280fb007e006422081b5040e150400a8063055d005600e801480c738cc0ee807b00c6135a03dc1dd084e3fca031c711001a0e6c2e290d509fa02843fd8f4107ea3d241518f4c808300cc00681c10082442c0c78087086a00d4055405f89920032012c00d0996009202cc033003a0f24628805900be08fc5ed82930bba008c4cc405f80660f24458823f0965016645886f3048212ca019c033024d010e19c8376806705c402c809304ee26740428247003a0054478828502fe0c04018c431114d0076123823f08c600cc018805902f205c400e86eb001a0e6c2e28f93042e135c2ab8435207e00b442d83a905e500ce0558a7a806308fc01881710dd6085c019803102e2036c00e86eb0036186c1968435008602ac101806300be0b5c073846303d1010e2ab830505aa00d404283c9096500d6006839b0b8a00b442d8e6f01be0bcc13a89b4806700c40b886eb0c420892018c171000e3e4a012c05901c500760a1800c8037)) (q (ReplayFast.packedGroup 6 0x228415f801f00461b141c682fd00e5008e011801f057e301408f80570046007c0068c2f03a6018c36f85ed00ea4f5c5ac8c1b0092075c0358c2906060bac0648c3717d62fd42478163247a263c1b98b3301de0c3a024c06b1852018c36f81d312b62c14437889d0e7236d465691bf0fc202c404e86a7224a1d5c08081ec8047015c08f800d05fa05cc0118c2f00c601ac6028b050dbe4f5c2f68c2910de01d45ac8c1b113a1ce46da8cad237e30342e080cb0fc602bc04e86a70f321d5c1b98d9507c2435c1a18781066e0db2011c00d00ae047c0118c0100f250d40158b4e8047003417e817300ae047c0118b0100920d0c04882e517ce016c03a836f0f2a1e7c3cc87670f861c8440580d704b208dc0cf86ab0892307c87a824f059d024600693a48093003401182fd02e6015c076805b0bda305c9eb8b550196170406f90e107be01240078001070e2f7c83a82e50122032434286290711008e02b8075001a03b417e80df0d020d0c80587e30f3247f4197802300e601f406180ab01660d8a061c0cd05ca04bc870805900960dcc5314073801a037c340834300ea402c3f1879923fa0cbc011800f073603340b98273023e51349be80ad0b460f8402483b705fe22144b64057835601cc17e8087001a06c41348173260e1f7c3f087e5224a205c406838305ca0bfc17181eb010e1b7c1a38195072e015a039c1ab057e007a006c461001a008413480711521008603a8020801b117c061809501be047c0068c3700e606ac61480c501d200dc2498b0508c213040428ede818b003460280c30356025461b86d3023e037c2308085153e3b440e583e30bda306a01bc59707e5003601b82c908c2047c06f80c3012a2a447688ee5001a03a41f18a9508a64f3c54b40c388c2117c08340b985fa007a048c625059608044b34081875e03e203fc3d5134d01ee066844d001d017e06f80cf10da2a94346814f03f613fc54140538522020c00f4049819a0e14007403f8316429201ecad7012a2b3a014c02904f600f417c81c6807b00a413d8315071a0adc01c4029818e00f40de80530052012401f86870b2e1344007909c80a7025413d845f03fe00f40de80c70b2e00fc0c1872510622034956825e807b014c01e845f042900f601e81c7009245e2029c03d06d200f402982ff04f5014e0ff81c7005200fc0c181e3030e471a024c03f030600a40f18491092e085404a827a807b0b7c17082f904f600f40248214807b031c369845f248607fc143825f08a616a401e821080930b8401481e305f201ec13d403f818e012413d86d3007e090c2d584690052078c1a4834d00a6085402f801f05e2071c0df91c715e2147c3bd87730b2a165c2c987b30eb21d9c0de81a7050e02e4116922301220b9490f82e10cd6044c2f482ce80bf014c10a845f00bd014e024827b0052078c029807b05be0b8203dc4ed00db0bc400f40538052078c5d681c6807f00fc13d804982660be40ff81c705760bfc00f403f8052078c063803f0b2e127c11d81c7037e0b7201fc053042a06f412f845f00a608540d382870052078c06381ff0562204c3be91c7007d00f631983090cde012401e87b10f924c0a029c02903c62eb401fc23b038d00a601f802905f609ea014c05305fa007c014805f857e07fa014c8110f661f9c02f8197007e076c014825f018e085436f931909ce06f4245848f030605ac22a821123b60a1c1c2811080bf00a410a8b3d0fca2034029c03f04be00a410a80c704760e0c121403f838e00a48fa821480530bf400f809504f600a422f81ff0c0e031c229825f042208ec0fe824280530bf422f8368803f00a4230801f00da01ea00fc02900be014c00f845308c2490c22f82f70256260a00fc02908c2020402f80530052117c01f807f0b2e007a040c02908be13ec068407f8052025422f80d108c20b2453b403f80be014c014925b098201b402f80530052496c01f8095097a11840aa81bd14ce28fc45d807a80db00a422f942e80bf234c22f8028807f00a422f802901a211841868310805300fc014822300da00fc014822300fe04b2014c03f0052017c040805304760acc2d582f9066a1274656856d063d01fe01f823b00a6118c161831080db034417b82c500a500fe03680db00be074c01486df00fe01b401f82f9169100fe036805f03a600a406188d501c203442b582f715b2127493e87510fbe1f843559125102e00fc06240e188c600a402f80c300da0bdc56c927d0fca1c743f1872f093a235446881d314aa01c491d819f029203fc02780c585be2d02061c2f7018600a402f81d30dbe4f5c57140c380be074c01486df242649f2036c23b00d902068fa805e80db017c8fa805280af19bc01f9219256a1dbc86886310c5e3ca2027d19b0fc244940e9804f020645f201fc7670dbe486433792a9256a044c3b78605229a1794070402d80da015a014c05f0236014c17c803f005a00a404082df05ee030c31d80c48237046c161846300f504460c98483085a0f0a02fc05f120a017c029846311a504164db920680bf041402f831d05f22eec369823b168a4f5c5cb4105863a071417b8aec803f46e400f8d8d02223b9206cc1b904620a8204ac45f05f20bfc1fb406b812a30dc0d5806300e630bc0358b0524fa1b7c0ea80d924262d6206cc095186e018c0398c2f00d6) (ReplayFast.packedGroup 6 0x19ec07493db091613a43f2871d01ae012406a401d8046002c006830302e6016c231819d0c361b94343801d0f6a19ec07493db091613a43f091252566290c15e8c9c803b2a6417f8017857a007a005c05b001a03dc023800b02e6221427587e30e5e008400b804b15fe30ac4a18947003a067c0168a9900e210ac0a4801f01fe013c1728be4805b118c011401d8096513403a8bfe802f00b400b805b01ee00340058173008e2214275807d00421f84892803300b600bc31d80590046118c00e830700bd00b6010805b01ee00340058173008e221427587e5101a1c743ef87cb0fc61e640119213005a015c1a1846300e6018c57d8b4f020a2fea039c5ed016a48ec548406380de4d942b6807506e20eb441c80630f0235249034057801a002c0b9805b01ee011c44284eb0042484c3ef87ad1d32017402b8023001a118c5fd8b4f15220214946813500e23aea02bc05b001a002c0b9802100ba03dc023888509d61f7c3d68e992426008c4298bfb131e2d3a016c02100b600340058173005a01740b4402d80b6015c0058b0701ee00340b98047110a13ac3f2871d004200b440680730bda05a2039c34312c203dc60e90e106e61d5c11b86710ce615942af856d0641017603a902680430654043805b01ee00340058173008e221427587e5101a0084074859726ca09a2010c00b03d6016c07b800d02e6011c44284eb0fbe1f2c0be8195240e0dcc04387e5101a008c02e826907060a6487083430042409a02ec05d01c6008a02ec04702fa002c0f5805b01ee00340b9888509d61f7c3e58195240e0dcc05f400b808e016c07b800d00ba01cc074800f091a002c27387df0fca1f2c38e880d0112021c00b804b03a601d403780d7074206748f64089a6ca165c1d6806f032901ce02e800d02f2011c02d839b00e604741df93dd0ada01d43f187e5289a1e6438e880d015e0dc40378cd126c901ce1cd805d02f2011c02d80f709ce1f8c3f287990e3a2034039804b185605f42b6808b00ea01bca268371015e189a039c05b004601cc23183bc80e7016c07b84e70fca203438e839b00ba05e4011806300de021c1c182990042003408b80870ada016c8138343026a39140a68f3480df01d4069406380b603dc27387e50e3a1f8c3cc8063010e005c03a866d220e035c05280ad033a02cc057923d01560dcc2e083e106860dbc1b585670c4d018e02d80f709ce1f9440687df0f96008c2b6936517ae16a4031834706760654053808b0e1a435c39f8d8308de101422a81ba80c715b45eb85a50b52139c3f2880d046e1f8c3cc8075289a0dc40ce80af247a487432f8ce280bb00340bc804700b603dc011826900f224cc49a810902d225a45ff93dd0cda1f7c90987ad169e018c1cd8089019a023c2c9805d04d201e40398db480bb0f1c1cd93dd0fca1c74016806f247a338c3d4871500ba10ea037c19d02c2057ca26806f0151023e134805b02124a5a045c5650b2a1722044c00b022e0224146808b011e48f2031cbff00f209a4074800f06ea2fec9468853131d011e011804700c601d4039c07108c62a42031c047004609a4010c4630041015e07b8017032a2d6c58a93dc809301c4168404780b603dc02381d3009213bc3f187e50f3220340318afb00fa15b41b8805700e5018e023805b01ee074c27787e50e3a035c056816b00c612e40489051003a0af405c4063801a03a400780631da620dc0424091801a12e404880cd241e002a048c04700b603dc0e984ef0fca1c7425c80db02d6035c0cf80ad0fc61f142e088270646100c1a19027088a104c5fe40478092016c07b819503d6036c006805b010e09a42b6804701d2165c24c91fe808f09a404384b9008e47645eb83430139012602d80f7001a05e41738049010e06541cb927d0fca203404880e904d215b48ec8383195a0d0c14c809d8b5204bc8f2827c81230654043876300b5012602d80f714da003417384ef00921f94074871d01ae02cc0488017183a2d6c1c290e102ee0d0c2b691d881230034173802300b603dc27787e50e3a035c05987e30f3201240488073001602742b6836b01560d0c097409d819a2d3c2e0812f08aa015411c407380e603a2048c05b093a008c07b800d05ce13bc3f2871d01ae02cc02480e914da024404e80cd00e6002a04ec2e709de1f9438e80d7033e02b43f187c5009203a4191834323b201e45eb86ab089205b2048c5a30ea202942e080aa80e70034197806b920e12c40b8405b804600340d8805b00d60b9c600856d02b201d461880370da603a42f693d7182e2d540398091025e115431640918362016c1738c310da64f5c5aa85ed182e01d42b6894f129630949c8815d0cda0244239935106e643841a1836f0f3e1e64390880b005a034c9b290cb013a360c2ca85930b4e07b438384090e75024636985ed00ea15b43e787d10f321f1438e880d06de0dc401680d701a64d94865819f0b2a20e42d387810f161cfc26f835680e74a348f283dd068630941b9836f240e1f343cb406b801a2c04060814105fa2412031c0a30015017e172801e80af17242cb8195181a2c1a024c1d301e1008e011804901f6018a024c00d00460f04042811f01be012461781ab180a2a7c36f943500ea40a405b8b591da23b941a180fd105622d4007881908ce43cc000839b05fe017a024c023001a))) (q (q (ReplayFast.packedGroup 6 0x20c07a88cc8003002421a8001003e000c0ee400f8056086c10c8e9722763b92000c2e500120a2c1788035031e0a24139800f2402421c00c80130cce1bb406d822b00260004012400f80120bc406d828b006a08cc144826104c6006410082f100160bf40098851082213740b986cf062e1ddc3cc801310a200ac197801522c211740078055251a009a00ac2f100160b0c10d821906e2005201ac009002600ac26740258056451c08b803f22763d5480f80252035003e00080cd001e22348fd82cb067a11f2004c0090512000a004c03501ea0a2c2fa92df003e0024300802b00d200f418c831b04d60a5414b80e701b2001c4ac403d856e002a01bc39b006e447a01ac1dd006900ee71d8eb3044e3a2a00ac2f105fe005201ac01f0b42257c3a1874921a61e1c01d82190a4600ac30f803507f500ee10c802b1c763acc0c68e8a806b00d401d80a30c3d00ee01581a0806f0fec01ac4f1001d00ae015800b010a0adc017c01f08c60062015c21b010a05441e4806d04e6021410682750502077407a831b1ea63d741be83f90965006606d80050055005e06d82f1002e0be40178018806708ec011402180160b0c15b801f0042203c98890f5151a093c34782fd1499001e17b800705be0be4377823b06323e4c09486ef1f26085c22f8679001e10d4035402f85be0bc417b80bd003e13b402840238046036c019802f000a2d7a019c45f05e2007c01982bd14bd00ce06d82f1003e0b7c17b82f9006a00cc15e8a3c806b0af4530403389da0af452b402f8046194c0028a5b05922d7a011c023005a118c00f8005054a2d2a016c2f101b5008e06d82f1003704dc0018f570896509c1e4801b01e60ff200dc2df08010056029824f05fa0b940914013824e004c23280688027049c23293a9085e049c21b8015083e006c2328e3304e6004c09c80231e62039441040238a6a07dc3a388050d1a183c78582131c85004e093843708ca04e4217843701ea014c00a841f003611947198273049e1564040802d00460e6c009829f0c8e2082016d0211d2a00960a38820804714d40fb87490e261d0c869803b136a44ec96092c30d16025c954401b886e0054139812708ca006c73c8f071f2a3d3c7d28fe5011a013200dc43708ca38cc00a8273004638d4726801b0e61008e2968465086e38cc00a827300463bac77b8f010832051c0f78589064a178c0758653021618dc6578722804714b423284371c660054139812700463d047a4842f1e961a3425d828e804714b400d8023085e3f82011c02303de023407583250832051c329810b23de1c8c7c686f8804710bc7d0401b8a5a1a341d7817f0772167c7cf40158a76037421b80f500a6144c2a3801505aa15e406f40158a9206a409f400d950a29fc5d68a40800710cc0068437000601ec00a801b045e0034030814b0872019c032801f081e0b4c017401b801a006c22b805516e600ca00dc003086e20fc1e2800d249203f400d845510a62dcc91f401b803e06f4160801b18e209240118c40802b000c21b801f02320f1441f801480471b7c05b4015837a0bdc15c8098800710dc006802309ea13dc0128453005a226400a8003132d00b622984230046009408c84f5012a00340a28359163a00b40328188805b04548e7854e804b003422f8437003e1184229822f06b60f8c1e68d53037a00141608c408047117c21b925b078a20fc230884a801b0094016822f086e10e4042802304760be416f831b001a00d45bf8217130500d62198439010a00d2006c01f0fba003408785f2806b007c0bb8f9300d24ea4087868d0be60dfa011c025001647d4482845f0046260a016c43708720094042801f006a043c016800d05d617ca01ac025010a10e400f87dd005b0bdc2eb4025886e00b408c8151006a10cc21c846108c6009417c8998804b14fc012806b001e050a01ac463000900ce0a88f92805f1094934402d88c6037a006c9a500fe0d941ea8a6b04f23ea2002c00508c2007401182f1005a001400582c3012a002c09d808509ca037c09e8029007a02840e885ed157a3b441f181bd006e0034528402d80460bc40164023803e021406f942f027a007473b828305023b9c21c8e60800b0014011802d858a002a013c0cd0cf1008e00282bf00d9007603a80770051001600e80db000a15b40118027005e0be41d881c5005a2db45b18ca4805f00142b6802f195a072427486a70b4616ac40d87df0fca08f43e5871d00ea017457b944d06862d9405683e106460dcc3f48b6a805f00141af8b6d04da16ac0e2922f0da60be4652402d893a2f5c2d582f916e1009e0ef8adf286a2cda011c01d0259001601a8043008202cc03a81d301ae1c743f282f90009007600e80350476008200ec01d0456037c11d8023131e033441240238016234c15b800d0ada07e4010826d166e0b9403a8bf723f2043431c87770ef61a9c3a6871f2516088489d806e804347d4005401d8476002c0ea81d104d9003600582b70171002e006800b00460c0c0b9805b003a021c0f5930705fe0bb43ef87e1003e0b8c3b39125026605f4013911924d600a4127918303e90076006800b00460c0c0b9805b003a008424884e902ba1f84892818502b20bfc23181208043056457d401d801a002c011830302e6016c00e84630042012c54c80712899008630d86e50f6a) (ReplayFast.packedGroup 3 0x5c0a9803d05f20bdc019801b003205dc00182df055221c4014849d0062014a00ac0170006037c8b08017007a00cc0f0801b002a3e4a00bc06d005d003e007822b002d006e139822b0035000e1398002803f049400f4023804608a400f402b8c5a008a014c2730745009e4c78022804b09cc4c1401984564af200ac22b107900060008e3480271704011400f8126026a004c029037a027c5218a530f8e2932000c009043609cc00040098056002400980f51a1e16840fb874321a6007c016822b001e32f4009802b043200da007c02b043200ea004c01f005a08ac00440018002007a004c02b001e135a000c0030002)) (q (ReplayFast.packedGroup 2 0xfc415e825f03462a9a005c01106a9002601e800180060004002806d0d890006036800b0072000c05c81bf000201e40bb91f10ef61f9c22f800b02ca49f40b3400188be000c005801d05860aac0428001017205ec01c800d008a451c0048021019a00ac0098027003e02ec011400388c61184002801501be) (ReplayFast.packedGroup 1 0x18001000e00140124007801200cc22f82f905ee00040018085000e0b7c2ac80f5021e002c00e800f079e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28400 : (runProg 6 (evenMask 217) (s28400,get4 s28400 0) p28400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h28 h40 h84 h86 h88 h94 h100 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28400 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R (R Z7381 u40 40) u118 118),(R u1 Z4 1)⟩,⟨Z961,Z4825,Z961,Z961⟩,⟨(R Z2082 u100 100),(R Z5713 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2965,(R Z6639 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4048,Z7795,(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 Z1302 28),Z4988,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2342,Z5828,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z6772 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z465,Z4388,Z465,Z465⟩,⟨(R u94 Z1545 94),Z5144,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2514 49),(R Z6063 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R (R Z6911 u70 70) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z692 u30 30),Z4592,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1894,(R Z5532 u100 100),Z1894,Z1894⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6234 u85 85),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3632,(R Z7168 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7475 u85 85),(R u65 Z29 65)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4867 u100 100),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5740,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z3007 106),(R Z6695 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z268 u22 22),Z4108,(R (R Z7830 u40 40) u118 118),(R Z268 u22 22)⟩,⟨(R Z1392 u92 92),Z5011,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2369 u42 42),Z5869,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3232 63),Z6814,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4458,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5171,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z6108,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R Z7012 u70 70),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z737 15),Z4648,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1931,Z5553,Z1931,Z1931⟩,⟨(R Z2779 u22 22),(R Z6314 u85 85),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3661,(R (R Z7198 u82 82) u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z7631,(R u65 Z63 65)⟩,⟨(R u88 Z1217 88),Z4908,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2187 106),(R Z5759 u100 100),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3049 127),(R (R Z6724 u40 40) u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4170,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 Z1410 28),Z5042,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u106 Z2387 106),(R Z5970 u85 85),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3256 127),Z6855,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z565,Z4532,Z565,Z565⟩,⟨(R Z1761 u100 100),Z5419,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2594,(R Z6163 u118 118),Z2594,Z2594⟩,⟨Z3467,(R (R Z7038 u82 82) u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z757 79),Z4732,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1974 u70 70) u118 118),Z5586,(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R u127 Z2852 127),(R Z6543 u40 40),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3706,(R Z7256 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,Z7756,(R u65 Z127 65)⟩,⟨Z1264,Z4965,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5792,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3109 108),Z6745,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u88 Z398 88),Z4336,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u94 Z1529 94),Z5104,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6016,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6879 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4549,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1817,(R Z5472 u100 100),Z1817,Z1817⟩,⟨Z2658,(R (R Z6206 u40 40) u82 82),Z2658,Z2658⟩,⟨Z3557,Z7106,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z790 79),Z4757,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2029,(R Z5653 u100 100),Z2029,Z2029⟩,⟨Z2912,Z6590,Z2912,Z2912⟩,⟨Z3759,(R Z7279 u82 82),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,Z7396,(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z4849 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2102,Z5717,Z2102,Z2102⟩,⟨(R Z2986 u42 42),(R (R Z6647 u40 40) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z194,Z4066,Z7804,Z194⟩,⟨(R u94 Z1320 94),(R Z4992 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2347,Z5834,Z2347,Z2347⟩,⟨Z3182,Z6778,Z3182,Z3182⟩⟩,⟨⟨(R Z482 u42 42),Z4408,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5148 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6075 u40 40) u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3342,(R (R Z6916 u70 70) u82 82),Z3342,Z3342⟩⟩,⟨⟨(R u94 Z703 94),Z4612,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1901,Z5537,Z1901,Z1901⟩,⟨(R u49 Z2707 49),Z6256,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R Z7175 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,Z7591,(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),Z4877,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2169 106),Z5745,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3011 106),Z6706,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z272 u22 22),Z4120,(R Z7838 u118 118),(R Z272 u22 22)⟩,⟨(R u28 Z1398 28),(R Z5018 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u106 Z2375 106),(R Z5954 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3239 63),Z6839,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,Z4468,Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5181,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6132,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R (R Z7018 u40 40) u70 70),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z743 79),Z4692,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1941,Z5557,Z1941,Z1941⟩,⟨(R u63 Z2814 63),(R Z6340 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7218 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z3942,Z7737,Z88⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4915,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2214 u44 44),(R Z5766 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4180,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5047,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u106 Z2391 106),Z5990,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3260 127),(R Z6861 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4536,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1773,Z5430,Z1773,Z1773⟩,⟨(R u113 Z2622 113),(R Z6172 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,(R Z7047 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z762 15),Z4739,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),Z5600,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6558,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3722,(R Z7264 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z139,Z4014,Z7767,Z139⟩,⟨Z1282,Z4970,Z1282,Z1282⟩,⟨Z2295,Z5807,Z2295,Z2295⟩,⟨Z3124,(R (R Z6749 u82 82) u85 85),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4362,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1533 94),Z5109,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6024 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3293 127),(R Z6883 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4556 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1834,Z5486,Z1834,Z1834⟩,⟨Z2664,(R Z6212 u82 82),Z2664,Z2664⟩,⟨Z3591,(R Z7135 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z810,Z4766,Z810,Z810⟩,⟨Z2064,Z5660,Z2064,Z2064⟩,⟨(R u49 Z2927 49),(R Z6596 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3763,(R Z7287 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R Z7444 u85 85),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),Z4854,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2108 u42 42),Z5722,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2991 u42 42),Z6659,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z213 1),Z4080,Z7816,(R u1 Z213 1)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5002 u100 100),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2352,Z5856,Z2352,Z2352⟩,⟨(R Z3200 u30 30),(R (R Z6786 u40 40) u85 85),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z488,Z4420,Z488,Z488⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5155 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6092 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,(R Z6992 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u94 Z716 94),Z4628,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1918,Z5541,Z1918,Z1918⟩,⟨(R (R Z2750 u85 85) u118 118),Z6272,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3649,(R Z7184 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,Z7601,(R u1 Z38 1)⟩,⟨(R u88 Z1161 88),Z4893,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5749,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3023 63),(R Z6712 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4146,(R Z7849 u118 118),(R u15 Z305 15)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5025,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u106 Z2379 106),Z5959,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3248 127),Z6845,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4508,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1724,Z5185,Z1724,Z1724⟩,⟨(R u49 Z2548 49),Z6140,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R Z7023 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1946 u40 40),Z5575,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2834 127),Z6435,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3684,(R Z7224 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3976,Z7744,(R u1 Z101 1)⟩,⟨Z1236,Z4919,Z1236,Z1236⟩,⟨Z2241,(R Z5782 u100 100),Z2241,Z2241⟩,⟨Z3068,(R Z6733 u85 85),Z3068,Z3068⟩⟩,⟨⟨(R Z375 u40 40),Z4313,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1471 u30 30),Z5053,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2398,Z5998,Z2398,Z2398⟩,⟨(R u63 Z3265 63),(R Z6866 u40 40),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4540,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1787,Z5455,Z1787,Z1787⟩,⟨(R u113 Z2633 113),(R Z6184 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R Z7052 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z766 15),Z4743,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2007,Z5607,Z2007,Z2007⟩,⟨Z2891,(R Z6564 u118 118),Z2891,Z2891⟩,⟨Z3738,(R Z7269 u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4028,Z7773,(R u20 Z158 20)⟩,⟨Z1287,Z4975,Z1287,Z1287⟩,⟨Z2318,Z5812,Z2318,Z2318⟩,⟨(R u63 Z3136 63),(R Z6756 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4370,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5113,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u108 Z2491 108),Z6028,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3298 127),(R Z6897 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4573 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5508,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2668,(R Z6222 u82 82),Z2668,Z2668⟩,⟨Z3613,(R Z7150 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4815,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2071,Z5676,Z2071,Z2071⟩,⟨(R u113 Z2943 113),Z6607,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3769,(R Z7291 u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R (R Z7461 u40 40) u85 85),(R u65 Z25 65)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4858,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u106 Z2116 106),Z5729,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3002,(R Z6668 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z249,Z4092,(R Z7822 u40 40),Z249⟩,⟨Z1383,Z5007,Z1383,Z1383⟩,⟨Z2362,Z5864,Z2362,Z2362⟩,⟨(R u94 Z3216 94),(R (R Z6791 u85 85) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4430 u100 100),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5162,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2534 113),(R Z6100 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,(R Z6998 u70 70),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z730 15),Z4636,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,(R Z5548 u100 100),Z1923,Z1923⟩,⟨Z2774,Z6290,Z2774,Z2774⟩,⟨Z3654,(R (R Z7189 u82 82) u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R Z7617 u40 40),(R u1 Z42 1)⟩,⟨(R Z1181 u85 85),Z4901,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5755 u100 100),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3035 63),(R Z6718 u70 70),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4156,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1406 28),Z5030,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2383,(R Z5963 u82 82),Z2383,Z2383⟩,⟨(R u127 Z3252 127),(R Z6849 u40 40),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4518,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1755 106),Z5189,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2569 113),Z6148,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R (R Z7034 u70 70) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),Z4720,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1955,Z5582,Z1955,Z1955⟩,⟨(R u127 Z2846 127),Z6536,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3699,(R Z7249 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,(R Z7750 u40 40),(R u65 Z116 65)⟩,⟨Z1254,Z4955,Z1254,Z1254⟩,⟨(R u108 Z2274 108),(R Z5786 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3099,Z6740,Z3099,Z3099⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4318,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1492,Z5088,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6008,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z6871,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4544,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1812 u100 100),Z5462,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2647,(R Z6198 u82 82),Z2647,Z2647⟩,⟨Z3536,(R Z7100 u40 40),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z786 79),Z4748,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2024,Z5621,Z2024,Z2024⟩,⟨(R u88 Z2903 88),(R Z6576 u40 40),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3746,(R (R Z7274 u40 40) u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z172,Z4036,(R Z7781 u40 40),Z172⟩,⟨(R u28 Z1292 28),Z4980,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2330,Z5823,Z2330,Z2330⟩,⟨(R u127 Z3152 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4378,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5127,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2504,(R (R Z6035 u70 70) u82 82),Z2504,Z2504⟩,⟨Z3317,(R (R Z6904 u70 70) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4579 u100 100),Z671,Z671⟩,⟨Z1880,Z5519,Z1880,Z1880⟩,⟨(R Z2695 u84 84),(R (R Z6228 u82 82) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3617,(R (R Z7156 u40 40) u118 118),Z3617,Z3617⟩⟩,⟨⟨Z917,Z4821,Z917,Z917⟩,⟨(R Z2078 u100 100),(R Z5708 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u113 Z2953 113),(R Z6624 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3794,Z7331,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R Z7382 u40 40),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z4827,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2083,(R Z5714 u100 100),Z2083,Z2083⟩,⟨Z2966,(R Z6640 u40 40),Z2966,Z2966⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4052,(R Z7799 u40 40),(R (R Z191 u84 84) u100 100)⟩,⟨(R u28 Z1303 28),Z4989,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2343,Z5831,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6775,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z470,Z4392,Z470,Z470⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5145,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2518 49),(R Z6064 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R (R Z6913 u70 70) u82 82),Z3324,Z3324⟩⟩,⟨⟨Z693,Z4600,Z693,Z693⟩,⟨Z1896,Z5533,Z1896,Z1896⟩,⟨Z2700,Z6242,Z2700,Z2700⟩,⟨Z3635,(R Z7170 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,Z7588,(R u65 Z30 65)⟩,⟨Z1037,Z4870,Z1037,Z1037⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5741,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3008 106),(R Z6702 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z269,Z4112,(R Z7831 u40 40),Z269⟩,⟨Z1393,(R Z5012 u100 100),Z1393,Z1393⟩,⟨(R Z2370 u42 42),Z5870,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3234 63),Z6815,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4462,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5178,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6112 u85 85),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R Z7013 u70 70),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z739 15),Z4676,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1932,Z5554,Z1932,Z1932⟩,⟨Z2806,(R (R Z6323 u40 40) u85 85),Z2806,Z2806⟩,⟨Z3665,(R (R Z7199 u82 82) u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R Z7632 u118 118),(R u65 Z65 65)⟩,⟨(R u88 Z1218 88),Z4910,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,(R Z5760 u100 100),Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R Z6725 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4172,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5043,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2388,(R Z5972 u85 85),Z2388,Z2388⟩,⟨(R u127 Z3257 127),Z6857,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u28 Z568 28),Z4533,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1765,Z5420,Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R Z6164 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R Z7040 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z759 15),Z4733,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5589,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2855,(R Z6544 u40 40),Z2855,Z2855⟩,⟨Z3716,(R (R Z7258 u40 40) u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,Z7763,(R u65 Z128 65)⟩,⟨Z1265,Z4966,Z1265,Z1265⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5802,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3111 108),(R Z6746 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u88 Z399 88),Z4354,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u94 Z1530 94),(R Z5105 u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6018,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z6880,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4550,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1821,Z5477,Z1821,Z1821⟩,⟨Z2659,(R (R Z6208 u40 40) u82 82),Z2659,Z2659⟩,⟨Z3559,Z7128,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z791 79),(R Z4758 u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2058,Z5654,Z2058,Z2058⟩,⟨(R u49 Z2920 49),Z6592,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3760,(R Z7280 u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R Z7413 u85 85),(R u1 Z18 1)⟩,⟨Z969,Z4850,Z969,Z969⟩,⟨(R Z2104 u42 42),Z5719,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2988 u42 42),(R Z6649 u40 40),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z199 1),Z4068,Z7812,(R u1 Z199 1)⟩,⟨(R u94 Z1321 94),Z4993,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2348,Z5853,Z2348,Z2348⟩,⟨Z3188,(R Z6783 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R Z483 u42 42),Z4409,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5152 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6079 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3345,(R Z6926 u70 70),Z3345,Z3345⟩⟩,⟨⟨(R u94 Z707 94),Z4616,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1905,Z5538,Z1905,Z1905⟩,⟨(R u49 Z2719 49),Z6260,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R Z7178 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z7593,Z35⟩,⟨Z1129,Z4889,Z1129,Z1129⟩,⟨(R u106 Z2170 106),Z5746,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3013,Z6707,Z3013,Z3013⟩⟩,⟨⟨(R Z273 u22 22),Z4130,Z7839,(R Z273 u22 22)⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z5019 u100 100),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2376,(R Z5956 u70 70),Z2376,Z2376⟩,⟨(R u63 Z3241 63),Z6840,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4472,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5182,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z6135,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R (R Z7019 u40 40) u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),Z4696,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1942,Z5558,Z1942,Z1942⟩,⟨(R u63 Z2815 63),(R Z6348 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3672,(R (R Z7220 u40 40) u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3966,(R Z7739 u118 118),(R u1 Z90 1)⟩,⟨(R u88 Z1228 88),Z4916,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2217 108),(R Z5776 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3061 127),(R Z6730 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4184,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,Z5050,Z1447,Z1447⟩,⟨(R u106 Z2392 106),Z5992,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3261 127),Z6862,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4537,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1774,(R Z5433 u100 100),Z1774,Z1774⟩,⟨(R u113 Z2623 113),(R (R Z6174 u82 82) u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R Z7049 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z763 15),Z4740,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),Z5604,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6559,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3733,(R (R Z7265 u40 40) u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,Z4016,(R Z7768 u118 118),Z141⟩,⟨Z1283,Z4971,Z1283,Z1283⟩,⟨Z2300,Z5809,Z2300,Z2300⟩,⟨(R u63 Z3125 63),(R Z6751 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4364,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5110,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2477 u44 44),Z6025,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3295 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4560 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5501,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u20 Z2665 20),(R Z6218 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3594,(R Z7138 u40 40),Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4799,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2065,Z5661,Z2065,Z2065⟩,⟨(R u49 Z2930 49),Z6599,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3764,(R (R Z7288 u82 82) u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R (R Z7446 u40 40) u85 85),(R u65 Z22 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4855,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u106 Z2110 106),Z5723,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,Z6663,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),(R Z4084 u100 100),(R Z7817 u118 118),(R u65 Z233 65)⟩,⟨(R u28 Z1343 28),Z5003,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2356,Z5857,Z2356,Z2356⟩,⟨(R Z3201 u30 30),(R Z6787 u85 85),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u106 Z489 106),Z4422,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5156 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z6993 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R Z719 u70 70),Z4630,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1919,(R Z5542 u100 100),Z1919,Z1919⟩,⟨Z2755,Z6278,Z2755,Z2755⟩,⟨Z3651,(R Z7185 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,Z7602,(R u1 Z39 1)⟩,⟨(R u88 Z1162 88),Z4894,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5750,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3024 63),(R Z6713 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4148,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5026,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u106 Z2380 106),Z5960,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3249 127),(R Z6846 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4513 u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1735,Z5186,Z1735,Z1735⟩,⟨(R u49 Z2549 49),(R Z6143 u40 40),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,(R Z7024 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z748 79),Z4710,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1948 u40 40),Z5577,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2837 127),Z6438,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3686,(R (R Z7225 u82 82) u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,Z7745,(R u1 Z104 1)⟩,⟨Z1239,Z4920,Z1239,Z1239⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5783 u100 100),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3071,Z6735,Z3071,Z3071⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4314,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1479 94),Z5054,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2401,(R Z6004 u40 40),Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R (R Z6867 u40 40) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4541,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1788,Z5459,Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R Z6194 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3522,Z7065,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z767 15),Z4745,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2010,(R Z5608 u100 100),Z2010,Z2010⟩,⟨(R u88 Z2892 88),Z6567,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3739,(R (R Z7270 u82 82) u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z159,Z4030,(R Z7778 u40 40),Z159⟩,⟨Z1288,Z4976,Z1288,Z1288⟩,⟨Z2319,Z5813,Z2319,Z2319⟩,⟨(R u63 Z3138 63),(R (R Z6757 u40 40) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4372,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1538 94),Z5116,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u108 Z2492 108),(R Z6031 u70 70),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3299 127),(R Z6898 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4575 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,Z5509,Z1871,Z1871⟩,⟨Z2678,(R Z6224 u82 82),Z2678,Z2678⟩,⟨Z3614,(R Z7152 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4816 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2072,Z5683,Z2072,Z2072⟩,⟨(R u113 Z2946 113),Z6615,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3771,(R (R Z7292 u82 82) u118 118),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3849,(R (R Z7468 u40 40) u85 85),(R u65 Z26 65)⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z4859 u100 100),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z2135,Z5730,Z2135,Z2135⟩,⟨(R u106 Z3003 106),Z6672,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z256,Z4098,(R Z7827 u40 40),Z256⟩,⟨(R Z1388 u92 92),Z5008,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2363,Z5865,Z2363,Z2363⟩,⟨(R u94 Z3219 94),(R Z6792 u85 85),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z499,Z4448,Z499,Z499⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5163,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2535 113),(R Z6104 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,(R (R Z6999 u70 70) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z731 15),Z4638,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1924,(R Z5549 u100 100),Z1924,Z1924⟩,⟨(R Z2776 u22 22),Z6291,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3656,(R (R Z7194 u82 82) u85 85),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,Z7619,(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4903,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2179 106),(R Z5756 u100 100),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3036 63),(R Z6721 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4158,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1407 28),Z5032,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2384,(R Z5964 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z6852,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4520,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 Z1756 106),Z5191,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2570 113),Z6155,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R Z7035 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z752 79),Z4724,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1961,Z5583,Z1961,Z1961⟩,⟨(R u127 Z2847 127),Z6539,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3701,(R (R Z7250 u40 40) u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R Z7751 u40 40),(R u65 Z117 65)⟩,⟨Z1259,(R Z4956 u100 100),Z1259,Z1259⟩,⟨(R u108 Z2275 108),(R Z5787 u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3100 108),(R Z6741 u40 40),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u88 Z385 88),Z4322,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1499 u85 85),Z5091,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6013,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6872 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4545,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1813 u100 100),Z5463,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2652,(R Z6200 u82 82),Z2652,Z2652⟩,⟨Z3540,Z7103,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z787 79),Z4749,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2025,Z5623,Z2025,Z2025⟩,⟨(R u88 Z2904 88),Z6579,(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3749,(R (R Z7275 u40 40) u82 82),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z178,Z4038,Z7791,Z178⟩,⟨Z1296,(R Z4981 u100 100),Z1296,Z1296⟩,⟨Z2338,Z5824,Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R Z6763 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4379,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1542 94),(R Z5138 u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2509 49),(R (R Z6036 u70 70) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R (R Z6907 u70 70) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z676,(R Z4584 u100 100),Z676,Z676⟩,⟨Z1885,Z5521,Z1885,Z1885⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6230 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3618,(R Z7157 u40 40),Z3618,Z3618⟩⟩,⟨⟨(R u20 Z922 20),Z4822,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2079 u100 100),(R Z5709 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u113 Z2955 113),Z6627,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3810,Z7359,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7392,(R u1 Z6 1)⟩,⟨(R Z965 u84 84),Z4836,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2095,(R Z5715 u100 100),Z2095,Z2095⟩,⟨Z2976,(R Z6644 u40 40),Z2976,Z2976⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4062,(R Z7800 u40 40),(R (R Z192 u84 84) u100 100)⟩,⟨(R u28 Z1304 28),Z4990,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2344,Z5832,Z2344,Z2344⟩,⟨Z3175,Z6776,Z3175,Z3175⟩⟩,⟨⟨Z471,Z4400,Z471,Z471⟩,⟨(R u94 Z1549 94),Z5146,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2524 49),(R Z6068 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R Z6914 u70 70) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z694 u30 30),Z4608,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1899,Z5534,Z1899,Z1899⟩,⟨(R u49 Z2701 49),Z6254,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3637,Z7171,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z7589,(R u65 Z31 65)⟩,⟨Z1038,Z4872,Z1038,Z1038⟩,⟨(R u106 Z2167 106),Z5743,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3009,(R Z6703 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z270 u22 22),Z4116,(R (R Z7832 u40 40) u118 118),(R Z270 u22 22)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5016 u100 100),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R Z2373 u42 42),Z5871,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3235 63),(R Z6816 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4464,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5179,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z6120,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3415,(R (R Z7014 u70 70) u118 118),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z741 15),Z4680,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1933,Z5555,Z1933,Z1933⟩,⟨(R u63 Z2808 63),(R Z6335 u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3666,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,Z7733,(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4911 u100 100),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2211 u44 44),(R Z5762 u100 100),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6727 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4176,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z5045,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2389,Z5978,Z2389,Z2389⟩,⟨(R u127 Z3258 127),Z6859,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z576,Z4534,Z576,Z576⟩,⟨Z1770,Z5427,Z1770,Z1770⟩,⟨(R u49 Z2610 49),Z6168,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R Z7045 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),Z4736,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1976 u70 70) u118 118),(R Z5598 u100 100),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨Z2859,Z6547,Z2859,Z2859⟩,⟨Z3719,(R Z7262 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R Z7764 u118 118),(R u65 Z129 65)⟩,⟨Z1273,Z4968,Z1273,Z1273⟩,⟨(R u108 Z2287 108),Z5803,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3114 108),Z6747,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z401 u70 70),Z4356,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5106,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2454,(R Z6022 u118 118),Z2454,Z2454⟩,⟨(R u127 Z3291 127),(R Z6881 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4552,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1822,Z5479,Z1822,Z1822⟩,⟨(R u20 Z2660 20),(R Z6210 u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3560,(R Z7130 u40 40),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z793 79),Z4759,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2059,Z5658,Z2059,Z2059⟩,⟨(R u49 Z2921 49),(R Z6594 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3761,(R (R Z7281 u82 82) u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R Z7419 u85 85),(R u65 Z19 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z4851,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R Z2105 u42 42),Z5720,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2989 u42 42),(R Z6651 u40 40),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z200 1),Z4070,(R Z7813 u118 118),(R u1 Z200 1)⟩,⟨Z1324,Z4998,Z1324,Z1324⟩,⟨Z2350,Z5854,Z2350,Z2350⟩,⟨Z3194,(R Z6784 u85 85),Z3194,Z3194⟩⟩,⟨⟨(R Z484 u42 42),Z4411,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5153 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6087 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,(R Z6929 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z709 94),Z4618,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1906,Z5539,Z1906,Z1906⟩,⟨(R u113 Z2738 113),Z6270,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R Z7179 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z7594,(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),Z4890,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2171 106),Z5747,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨Z300,Z4136,(R Z7840 u118 118),Z300⟩,⟨(R u28 Z1400 28),(R Z5020 u100 100),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2377,Z5957,Z2377,Z2377⟩,⟨(R u63 Z3244 63),(R Z6841 u40 40),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4482,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5183,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6136,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,(R (R (R Z7020 u40 40) u70 70) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z745 79),Z4698,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1943,Z5564,Z1943,Z1943⟩,⟨(R u63 Z2824 63),Z6412,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3680,(R Z7221 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3973,Z7740,(R u1 Z91 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4917,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 Z2223 108),(R Z5778 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3062 127),(R Z6731 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,Z4186,Z349,Z349⟩,⟨Z1464,Z5051,Z1464,Z1464⟩,⟨(R u106 Z2393 106),Z5994,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3263 127),(R Z6863 u40 40),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4538,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1785,Z5443,Z1785,Z1785⟩,⟨(R u113 Z2624 113),(R (R Z6176 u82 82) u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3510,(R Z7050 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z764 15),(R Z4741 u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2004,Z5605,Z2004,Z2004⟩,⟨(R (R Z2884 u24 24) u40 40),Z6560,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3735,(R Z7266 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4018,(R Z7769 u40 40),(R u20 Z147 20)⟩,⟨Z1285,Z4973,Z1285,Z1285⟩,⟨Z2312,Z5810,Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R Z6754 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4366,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5111,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2478 u40 40),Z6026,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3296 127),(R Z6891 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4568 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1841 u40 40),Z5504,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u20 Z2666 20),(R Z6219 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3595,Z7142,Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4802,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2066,(R Z5668 u100 100),Z2066,Z2066⟩,⟨(R u49 Z2932 49),Z6600,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3765,(R Z7289 u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R Z7450 u85 85),(R u65 Z23 65)⟩,⟨(R u28 (R u20 Z979 20) 28),Z4856,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u106 Z2113 106),Z5724,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2994 106),Z6664,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4086,(R Z7819 u40 40),(R u65 Z238 65)⟩,⟨Z1381,Z5004,Z1381,Z1381⟩,⟨Z2357,Z5859,Z2357,Z2357⟩,⟨(R u94 Z3210 94),(R Z6789 u85 85),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u106 Z492 106),Z4426,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1606,Z5160,Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R (R Z6096 u70 70) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R (R Z6994 u40 40) u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z727 15),Z4632,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1920,(R Z5546 u100 100),Z1920,Z1920⟩,⟨Z2764,Z6282,Z2764,Z2764⟩,⟨Z3652,(R (R Z7186 u82 82) u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,Z7608,(R u1 Z40 1)⟩,⟨(R u88 Z1165 88),Z4898,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5751,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3025 63),(R (R Z6714 u70 70) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4152 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1404 28),Z5027,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u106 Z2381 106),(R Z5961 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3250 127),Z6847,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4515 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1736 u42 42),Z5187,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2550 49),(R Z6144 u40 40),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R Z7031 u70 70),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z749 79),Z4712,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1951,Z5579,Z1951,Z1951⟩,⟨(R u127 Z2840 127),Z6440,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3688,(R Z7226 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z113,Z3980,(R Z7746 u118 118),Z113⟩,⟨Z1242,Z4952,Z1242,Z1242⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5784 u100 100),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u28 Z3086 28),Z6738,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4315,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1480 94),Z5055,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6006,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6868 u40 40),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4542,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1789,Z5460,Z1789,Z1789⟩,⟨(R u113 Z2635 113),(R Z6195 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,(R (R Z7075 u40 40) u85 85),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z768 15),Z4746,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2013,(R Z5613 u100 100),Z2013,Z2013⟩,⟨(R u88 Z2895 88),Z6568,(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3742,(R Z7271 u82 82),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4032,(R Z7779 u40 40),(R u20 Z160 20)⟩,⟨(R u28 Z1290 28),Z4977,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2326,Z5814,Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z6760 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4376,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1539 94),(R Z5117 u100 100),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u108 Z2497 108),(R Z6032 u70 70),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3300 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4576 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1873,Z5510,Z1873,Z1873⟩,⟨Z2684,(R (R Z6226 u82 82) u118 118),Z2684,Z2684⟩,⟨Z3615,(R Z7154 u40 40),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4818,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2076,Z5700,Z2076,Z2076⟩,⟨(R u113 Z2947 113),Z6620,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3773,(R Z7304 u85 85),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R (R Z7471 u40 40) u85 85),(R u65 Z27 65)⟩,⟨(R u20 Z986 20),(R Z4865 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5731,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3004,Z6691,Z3004,Z3004⟩⟩,⟨⟨Z258,Z4100,(R (R Z7828 u40 40) u118 118),Z258⟩,⟨(R Z1389 u92 92),Z5009,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2364,Z5867,Z2364,Z2364⟩,⟨(R u94 Z3222 94),Z6808,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u106 Z500 106),Z4454,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1659,Z5164,Z1659,Z1659⟩,⟨(R u113 Z2536 113),Z6106,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R Z7006 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),Z4644,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1929,(R Z5550 u100 100),Z1929,Z1929⟩,⟨(R Z2777 u22 22),Z6292,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3658,(R (R (R Z7195 u40 40) u82 82) u85 85),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,Z7627,(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4906,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2180 106),(R Z5757 u100 100),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3037 63),(R Z6722 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4160,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5034,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u106 Z2385 106),Z5966,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3254 127),Z6853,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4522,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1757,Z5192,Z1757,Z1757⟩,⟨(R u113 Z2575 113),Z6159,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,(R (R Z7036 u70 70) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),Z4726,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1971 u118 118),Z5584,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u127 Z2849 127),Z6540,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,(R Z7254 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R (R Z7752 u40 40) u118 118),(R u65 Z118 65)⟩,⟨Z1260,Z4957,Z1260,Z1260⟩,⟨(R u108 Z2278 108),(R Z5788 u100 100),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3105 108),Z6742,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u88 Z389 88),Z4326,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u94 Z1527 94),Z5093,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6014,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),Z6873,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4546,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1814 u100 100),(R Z5469 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2653,(R Z6202 u82 82),Z2653,Z2653⟩,⟨Z3542,Z7104,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z788 79),Z4750,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2027,Z5630,Z2027,Z2027⟩,⟨(R u88 Z2905 88),Z6580,(R u88 Z2905 88),(R u88 Z2905 88)⟩,⟨Z3756,(R (R (R Z7276 u40 40) u82 82) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4044,(R Z7792 u118 118),(R Z188 u84 84)⟩,⟨Z1297,Z4982,Z1297,Z1297⟩,⟨Z2339,Z5825,Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R Z6764 u85 85),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,Z4380,Z459,Z459⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5139,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2510 49),(R Z6038 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R (R Z6909 u70 70) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z682,(R Z4588 u100 100),Z682,Z682⟩,⟨Z1892,Z5529,Z1892,Z1892⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6231 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3619,Z7159,Z3619,Z3619⟩⟩,⟨⟨Z936,Z4823,Z936,Z936⟩,⟨Z2080,(R Z5711 u100 100),Z2080,Z2080⟩,⟨(R u113 Z2956 113),(R Z6631 u40 40),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3813,(R Z7377 u40 40),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R Z7395 u118 118),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z4838,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2096,(R Z5716 u100 100),Z2096,Z2096⟩,⟨Z2978,(R (R Z6646 u40 40) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4064,(R (R Z7801 u40 40) u118 118),(R (R Z193 u84 84) u100 100)⟩,⟨Z1308,Z4991,Z1308,Z1308⟩,⟨Z2345,Z5833,Z2345,Z2345⟩,⟨Z3177,(R Z6777 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z481 u42 42),Z4404,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5147,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6072 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z695 u30 30),Z4610,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1900,Z5536,Z1900,Z1900⟩,⟨(R u49 Z2706 49),Z6255,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R (R Z7173 u82 82) u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7590 u40 40),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z4874,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2168 106),Z5744,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3010 106),(R Z6704 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z271 u22 22),Z4118,Z7837,(R Z271 u22 22)⟩,⟨(R u28 Z1397 28),(R Z5017 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2374 u42 42),Z5872,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3238 63),Z6817,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z506,Z4466,Z506,Z506⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5180,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6131,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R (R Z7016 u40 40) u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z742 79),Z4688,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1934,Z5556,Z1934,Z1934⟩,⟨(R u63 Z2811 63),(R Z6338 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,(R Z7217 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z3934 u100 100),(R Z7734 u40 40),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4912,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2212 u44 44),(R Z5764 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6728 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4178,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1413 28),Z5046,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2390,Z5980,Z2390,Z2390⟩,⟨(R u127 Z3259 127),Z6860,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u28 Z579 28),Z4535,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1771,Z5429,Z1771,Z1771⟩,⟨(R u113 Z2621 113),(R Z6170 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,(R (R Z7046 u40 40) u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),Z4737,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z5599,Z1977,Z1977⟩,⟨(R Z2880 u40 40),Z6555,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3721,(R (R Z7263 u82 82) u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u100 100),(R Z7766 u118 118),(R u65 Z130 65)⟩,⟨Z1274,(R Z4969 u100 100),Z1274,Z1274⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5804,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3119 u92 92),(R Z6748 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z406,Z4358,Z406,Z406⟩,⟨(R u94 Z1532 94),Z5107,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6023 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3292 127),Z6882,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4554 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1828,Z5484,Z1828,Z1828⟩,⟨(R u20 Z2663 20),(R Z6211 u82 82),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3589,Z7134,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z794 79),Z4764,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2060,Z5659,Z2060,Z2060⟩,⟨(R u49 Z2926 49),(R Z6595 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3762,(R Z7282 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7422 u85 85),(R u65 Z20 65)⟩,⟨(R u20 Z973 20),Z4853,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2107 u42 42),Z5721,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2990 u42 42),(R Z6652 u40 40),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z201 1),Z4072,(R Z7815 u118 118),(R u1 Z201 1)⟩,⟨(R u94 Z1333 94),Z4999,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2351,Z5855,Z2351,Z2351⟩,⟨Z3198,(R Z6785 u85 85),Z3198,Z3198⟩⟩,⟨⟨(R Z485 u42 42),Z4412,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5154 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6090 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,(R Z6970 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u94 Z713 94),Z4620,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1911,Z5540,Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6271,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R (R Z7181 u40 40) u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,Z7596,(R u1 Z37 1)⟩,⟨(R Z1154 u24 24),Z4891,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5748,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3019 63),(R Z6711 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4138,Z7841,(R u15 Z302 15)⟩,⟨(R u28 Z1401 28),Z5024,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2378,Z5958,Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z6844,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4496,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1712,Z5184,Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6139,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R (R Z7021 u40 40) u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z746 79),Z4704,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1944,Z5572,Z1944,Z1944⟩,⟨(R u63 Z2826 63),(R Z6424 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3683,(R Z7223 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3975,(R Z7741 u40 40),(R u1 Z92 1)⟩,⟨Z1235,Z4918,Z1235,Z1235⟩,⟨(R u108 Z2224 108),(R Z5779 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3063 127),Z6732,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,Z4188,Z353,Z353⟩,⟨(R Z1470 u30 30),Z5052,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2394,Z5996,Z2394,Z2394⟩,⟨Z3264,(R Z6865 u40 40),Z3264,Z3264⟩⟩,⟨⟨(R u108 Z604 108),Z4539,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1786,(R Z5454 u100 100),Z1786,Z1786⟩,⟨(R u113 Z2632 113),(R Z6182 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R (R Z7051 u82 82) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z765 15),Z4742,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2006,Z5606,Z2006,Z2006⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6563 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3737,(R Z7268 u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4020,Z7772,(R u20 Z153 20)⟩,⟨Z1286,Z4974,Z1286,Z1286⟩,⟨Z2316,Z5811,Z2316,Z2316⟩,⟨(R u63 Z3128 63),(R Z6755 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4368,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1536 94),Z5112,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6027,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3297 127),(R (R Z6894 u40 40) u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4572 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5506,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u20 Z2667 20),(R Z6220 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3596,Z7149,Z3596,Z3596⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4811,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2070,(R Z5669 u100 100),Z2070,Z2070⟩,⟨(R u113 Z2940 113),(R Z6604 u40 40),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3767,(R (R Z7290 u82 82) u118 118),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R Z7458 u85 85),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),Z4857,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u106 Z2115 106),Z5728,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),(R Z6667 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4088,(R (R Z7821 u40 40) u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1382,Z5006,Z1382,Z1382⟩,⟨Z2358,Z5863,Z2358,Z2358⟩,⟨(R u94 Z3213 94),(R Z6790 u85 85),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z497,Z4428,Z497,Z497⟩,⟨(R (R Z1630 u24 24) u30 30),Z5161,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2533 113),(R Z6099 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R Z6997 u70 70),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),Z4634,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1922,(R Z5547 u100 100),Z1922,Z1922⟩,⟨Z2767,(R Z6286 u118 118),Z2767,Z2767⟩,⟨Z3653,(R Z7187 u82 82),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R Z7614 u40 40),(R u1 Z41 1)⟩,⟨Z1174,Z4899,Z1174,Z1174⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5752,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3030 63),(R Z6715 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4154,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5028,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2382,(R Z5962 u82 82),Z2382,Z2382⟩,⟨(R u127 Z3251 127),Z6848,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4516 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1737 u42 42),Z5188,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2551 49),Z6147,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R (R Z7032 u70 70) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z750 79),Z4716,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1952,Z5581,Z1952,Z1952⟩,⟨(R u127 Z2841 127),Z6448,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3697,(R Z7248 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R Z7748 u40 40),(R u65 Z115 65)⟩,⟨Z1251,Z4954,Z1251,Z1251⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5785 u100 100),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3092 u44 44),Z6739,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4316,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1483 94),Z5056,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),Z6870,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,Z4543,Z618,Z618⟩,⟨Z1791,Z5461,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z6196 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,Z7097,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z785 79),Z4747,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2016,(R Z5615 u100 100),Z2016,Z2016⟩,⟨Z2902,Z6572,Z2902,Z2902⟩,⟨Z3745,(R (R Z7272 u40 40) u82 82),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4034,(R (R Z7780 u40 40) u118 118),(R u20 Z161 20)⟩,⟨(R u28 Z1291 28),Z4978,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2329,Z5816,Z2329,Z2329⟩,⟨(R u127 Z3151 127),(R Z6761 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4377,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5125,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u108 Z2498 108),(R (R Z6034 u70 70) u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3316,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3316,Z3316⟩⟩,⟨⟨Z669,(R Z4577 u100 100),Z669,Z669⟩,⟨Z1879,Z5512,Z1879,Z1879⟩,⟨(R Z2694 u100 100),(R (R Z6227 u82 82) u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3616,(R Z7155 u40 40),Z3616,Z3616⟩⟩,⟨⟨(R Z889 u22 22),Z4820,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2077 u100 100),Z5703,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u113 Z2952 113),(R Z6623 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3774,Z7322,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R (R Z7473 u40 40) u85 85),(R u65 Z28 65)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z4866 u100 100),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5739,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3005 106),Z6692,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z262,Z4104,(R Z7829 u40 40),Z262⟩,⟨(R Z1390 u92 92),Z5010,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2368,Z5868,Z2368,Z2368⟩,⟨(R Z3224 u118 118),Z6809,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u106 Z501 106),Z4456,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5168,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6107,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R (R Z7009 u40 40) u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),Z4646,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1930,Z5551,Z1930,Z1930⟩,⟨(R Z2778 u22 22),(R Z6311 u85 85),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3660,(R (R Z7196 u82 82) u85 85),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,Z7629,(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4907,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2182 106),(R Z5758 u100 100),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3045 127),(R Z6723 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4168,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5035,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u106 Z2386 106),Z5968,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3255 127),(R Z6854 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z562,Z4524,Z562,Z562⟩,⟨(R u106 Z1758 106),Z5418,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6160,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3465,(R Z7037 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),Z4728,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1973 u70 70) u118 118),Z5585,(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R u127 Z2850 127),(R Z6541 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3704,(R (R Z7255 u82 82) u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R Z7753 u40 40),(R u65 Z126 65)⟩,⟨Z1262,Z4962,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5790,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3108,Z6744,Z3108,Z3108⟩⟩,⟨⟨(R u88 Z396 88),Z4328,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5100,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6015,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z6878,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4548,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1815 u100 100),(R Z5471 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2654 20),(R Z6203 u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3553,(R Z7105 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z789 79),Z4754,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2028,Z5648,Z2028,Z2028⟩,⟨(R Z2906 u118 118),Z6587,(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3758,(R (R Z7277 u40 40) u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4046,(R Z7794 u118 118),(R Z189 u100 100)⟩,⟨Z1298,Z4987,Z1298,Z1298⟩,⟨Z2341,Z5827,Z2341,Z2341⟩,⟨(R u127 Z3162 127),Z6766,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z460,(R Z4384 u100 100),Z460,Z460⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5143,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2511 49),(R Z6052 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,(R (R (R Z6910 u40 40) u70 70) u82 82),Z3321,Z3321⟩⟩,⟨⟨Z689,Z4590,Z689,Z689⟩,⟨Z1893,Z5530,Z1893,Z1893⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6232 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3620,Z7160,Z3620,Z3620⟩⟩,⟨⟨Z960,Z4824,Z960,Z960⟩,⟨(R Z2081 u100 100),(R Z5712 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2958 113),(R Z6632 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3814,(R Z7380 u40 40),Z3814,Z3814⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28400 ok28400)
