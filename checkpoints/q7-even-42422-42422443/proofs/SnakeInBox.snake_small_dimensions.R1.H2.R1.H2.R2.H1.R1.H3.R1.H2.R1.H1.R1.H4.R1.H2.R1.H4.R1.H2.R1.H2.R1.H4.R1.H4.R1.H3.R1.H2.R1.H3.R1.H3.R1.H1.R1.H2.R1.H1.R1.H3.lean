import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 909824986230177828) (lf 57349)) (node (lf 1318945) (lf 9298023783451228373008) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 9150449847353957941294) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104127590605) (lf 11946156082) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033271307) (lf 3457359) (lf 134148204068902) (lf 5033271307)) (node (lf 1581201) (lf 981890277923356696) (lf 1581201) (lf 1581201)) (node (lf 12544308436063486509076) (lf 9298023804341949300790) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13724936101522781798484) (lf 76972793364488) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1224996691971784712) (lf 3424633) (lf 1062952873401057340) (lf 1224996691971784712)) (node (lf 103916399648923) (lf 7379562406379015110684) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 1117002666804412488) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 16375513096) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 864793393975787578) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115941660810297348) (lf 136351925076026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 115461539381256) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 972854492306014220) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335431) (lf 3506479) (lf 13288128548) (lf 1335431)) (node (lf 1008911880453062800) (lf 864776894657298456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13758980237) (lf 900825490670551104) (lf 13758980237) (lf 13758980237)) (node (lf 16175194343) (lf 107764958167108) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559947) (lf 3490135) (lf 945849387216158762) (lf 15944059559947)) (node (lf 133603213631667) (lf 1080977167783411736) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 8043699252721969889338) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147507) (lf 107756703219720) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 3441023) (lf 9002956971651933814852) (lf 14161191059)) (node (lf 1423172670715281436) (lf 1134992876326518812) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1135030266031079580) (lf 9298140910026889052236) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 139105067245805) (lf 7969660049559096819724) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 1008919572671742019) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821732469624815622) (lf 119860189937736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 945860934504169484) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 81370840088596) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3244349) (lf 134148204068900) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 13690830872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998050958) (lf 112162266316876) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723048) (lf 1062972121162809418) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 112709673787525) (lf 3539297) (lf 118759201898546) (lf 112709673787525)) (node (lf 1098981675319574676) (lf 12080873500) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526963769429) (lf 7896125303430559924288) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 909824986230177800) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 136347495456792) (lf 9002983994349209714758) (lf 10182981046450943836164)) (node (lf 1135012671898681500) (lf 12483723322) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 12987084341976450662432) (lf 1135024762163740756) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056887) (lf 972854491231862796) (lf 1056887) (lf 1056887))) (node (node (lf 12684861595) (lf 7084252365015470014480) (lf 12684861595) (lf 12684861595)) (node (lf 48933166964805) (lf 136353267253326) (lf 48933166964805) (lf 48933166964805)) (node (lf 8255283307) (lf 1098983322371915796) (lf 8255283307) (lf 8255283307)) (node (lf 3326221) (lf 882786897804951572) (lf 3326221) (lf 3326221)))) (node (node (node (lf 108861718642823) (lf 3162439) (lf 107759119400998) (lf 108861718642823)) (node (lf 1433647) (lf 12080283672) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 1008923976355545174) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 16375513183) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 3342701) (lf 7969885255928744820796) (lf 5301723143)) (node (lf 1581237) (lf 864790094971142172) (lf 1581237) (lf 1581237)) (node (lf 1117015867454570696) (lf 9298122889031309770816) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153058410315284696) (lf 1062957271447273480) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12282159251) (lf 12886237248) (lf 14496366680) (lf 12282159251)) (node (lf 1581245) (lf 113261912113206) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 1564767) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 7748515293456293724172) (lf 2023647) (lf 2023647))) (node (node (lf 516123) (lf 138548129792016) (lf 516123) (lf 516123)) (node (lf 14497161414) (lf 138553498501216) (lf 14497161414) (lf 14497161414)) (node (lf 62129722712141) (lf 122609640030246) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490073) (lf 972858890352525332) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 882808885621522468) (lf 155655)) (node (lf 6509830173) (lf 7896125277042280857616) (lf 6509830173) (lf 6509830173)) (node (lf 1679437) (lf 8265069182209072152622) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 12819333180) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5033517067) (lf 3227987) (lf 107763548586026) (lf 5033517067)) (node (lf 1466419) (lf 1135012667535654936) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 918834385179476022) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 765693303332175880) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1204243) (lf 3187075) (lf 8707755023276515573828) (lf 1204243)) (node (lf 102816351084699) (lf 7896071240443822080028) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980386011) (lf 9150593976835685220424) (lf 16980386011) (lf 16980386011)) (node (lf 2072701) (lf 118754235842568) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 981890282822516800) (lf 3959644171) (lf 3959644171)) (node (lf 125907571875973) (lf 113262583201856) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 129757338238984) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 1098955282677825548) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597579) (lf 3309875) (lf 13556596772) (lf 1597579)) (node (lf 417827) (lf 963856087935844376) (lf 417827) (lf 417827)) (node (lf 130305886822541) (lf 981890283963367488) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 1099000917779185732) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143965709) (lf 3277145) (lf 103366038880306) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 123151745450008) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 1008908577555513402) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 129749620129800) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161240211) (lf 1335363) (lf 1062957271447568452) (lf 14161240211)) (node (lf 106115557187765) (lf 9150593952646429409308) (lf 106115557187765) (lf 106115557187765)) (node (lf 778331) (lf 963883575726997582) (lf 778331) (lf 778331)) (node (lf 16980598973) (lf 76968364376076) (lf 16980598973) (lf 16980598973))) (node (node (lf 18143888187405) (lf 1117015863829921888) (lf 18143888187405) (lf 18143888187405)) (node (lf 113812943986823) (lf 138551887888456) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129454243913) (lf 1098983321835044876) (lf 62129454243913) (lf 62129454243913)) (node (lf 3482023) (lf 765693307493105684) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 11945787430) (lf 13221601413)) (node (lf 58827831894059) (lf 14630469656) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 1080976072835465292) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 14093639762) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7526974222789667537028) (lf 3260771) (lf 7969939293626715226162) (lf 7526974222789667537028)) (node (lf 65424633159703) (lf 109961632350236) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865689) (lf 927847081992372288) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950943320) (lf 882808885621522440) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85771907383428) (lf 10469531676) (lf 118760812511306) (lf 85771907383428)) (node (lf 516151) (lf 13825900622) (lf 516151) (lf 516151)) (node (lf 1153045214564909216) (lf 1135030259721961556) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007727) (lf 7969759128750899150860) (lf 1007727) (lf 1007727))) (node (node (lf 12684894365) (lf 100065222246416) (lf 12684894365) (lf 12684894365)) (node (lf 48933166964745) (lf 15033172052) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 516132) (lf 16040960235) (lf 16040960235)) (node (lf 3457297) (lf 111060607123476) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271621) (lf 3342663) (lf 1062958370958917670) (lf 13745036271621)) (node (lf 61026049777679) (lf 131953475846168) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610195) (lf 1080983769416859738) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 1062968272133914712) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 3441009) (lf 909830485801779260) (lf 13892722831)) (node (lf 136352328237236) (lf 963869286773473308) (lf 136352328237236) (lf 136352328237236)) (node (lf 1117015867454570696) (lf 8855446067257749012544) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389615707) (lf 108858631045128) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 13691543628) (lf 16375513192) (lf 14429905047)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 105012755791880) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 108861046964236) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 918833289694380048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829040082955) (lf 819754099905314862) (lf 58829040082955) (lf 58829040082955)) (node (lf 110016824881924623630630988) (lf 882810541734133802) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391773) (lf 1098959680724336660) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 103361072824356) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 8043708236831480463376) (lf 4362346513) (lf 4362346513)) (node (lf 59928551661581) (lf 1008906384169500726) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 1004413780731969604) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 3375445) (lf 8707755008982864412714) (lf 11476770955)) (node (lf 11289668611578869858322) (lf 1008916274136809496) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804250415315) (lf 1135007169977679926) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461493) (lf 909808493555515400) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570207763) (lf 3391869) (lf 115461874925636) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 9150449837458353291292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980336797) (lf 963882476215369804) (lf 16980336797) (lf 16980336797)) (node (lf 70926889558125) (lf 134148204068872) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361547) (lf 1135012670153392192) (lf 10537361547) (lf 10537361547)) (node (lf 8412634141899923931268) (lf 123158187999296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134156258156740) (lf 122604942049292) (lf 134156258156740) (lf 134156258156740)) (node (lf 17248821441) (lf 945837291111481364) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3424567) (lf 14496235556) (lf 1089541)) (node (lf 160535408844834) (lf 1116978477548142616) (lf 160535408844834) (lf 160535408844834)) (node (lf 12322920488879339946054) (lf 918844287226576968) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855513644349823500462) (lf 13557555274) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 882803390479368242) (lf 9887797105876965343236)) (node (lf 12148170901) (lf 1008923970718318616) (lf 12148170901) (lf 12148170901)) (node (lf 48934106603545) (lf 8855446063959214129210) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130775) (lf 118753161691144) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496403) (lf 286744) (lf 115462009143366) (lf 15944596496403)) (node (lf 139100906021021) (lf 105564793733166) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 1135020364117213262) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 9395535884) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10477894764999764770828) (lf 98965710372880) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127008023109831) (lf 119860458373196) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 860285395295158292) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227913) (lf 7231970434992514236436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 12616957990) (lf 1006706695)) (node (lf 102816082649227) (lf 16912449560) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 1008919578309034062) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 852031) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095555379332) (lf 3211625) (lf 7453367414664683094076) (lf 918820095555379332)) (node (lf 16577388723) (lf 117658213859356) (lf 16577388723) (lf 16577388723)) (node (lf 66526426767385) (lf 963875879145603136) (lf 66526426767385) (lf 66526426767385)) (node (lf 13872528070710125199448) (lf 103361072824328) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 98966516703364) (lf 1134996726765027356) (lf 972888577166475338) (lf 98966516703364)) (node (lf 1564855) (lf 15033860192) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 9150566962934502342742) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 7231970430594467725324) (lf 2105595) (lf 2105595))) (node (node (lf 12684861581) (lf 112159850332176) (lf 12684861581) (lf 12684861581)) (node (lf 57729259970569) (lf 123159664394326) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 115455096930340) (lf 16040943819) (lf 16040943819)) (node (lf 3195157) (lf 115458653700116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205138888510980100) (lf 3260747) (lf 852006) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 864793387331960856) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158293) (lf 8264979114614571089974) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 666609712007053320) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 3539313) (lf 118759872987196) (lf 13892706439)) (node (lf 67624059232307) (lf 7379517370382741323804) (lf 67624059232307) (lf 67624059232307)) (node (lf 67626072694811) (lf 9298276011418640646208) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255135803) (lf 972888576092618760) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945329673) (lf 14631067738) (lf 9002984000946279481426) (lf 48929945329673)) (node (lf 1614019) (lf 109963645616186) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 105014769303560) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 111060070252556) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 981883684477681680) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 927840490962403374) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788191944845590604) (lf 14966669354) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3522845) (lf 108856349081636) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 972885277557686308) (lf 1335429)) (node (lf 12953329821) (lf 10469212184) (lf 12953329821) (lf 12953329821)) (node (lf 13758980293) (lf 102266661666874) (lf 13758980293) (lf 13758980293)) (node (lf 7449927727) (lf 14966882372) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 3359063) (lf 118758665027626) (lf 11476885643)) (node (lf 102816619602099) (lf 112155823800344) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415255) (lf 9150449853951027707962) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117027414004498612) (lf 81370839941128) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5570453523) (lf 3539325) (lf 134153572876356) (lf 5570453523)) (node (lf 35738222026781) (lf 918820091528314908) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980222109) (lf 8265105227498765598796) (lf 16980222109) (lf 16980222109)) (node (lf 14020102025499227619436) (lf 7231790286609372577804) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698111123) (lf 1008916278633300040) (lf 14698111123) (lf 14698111123)) (node (lf 47834058006599) (lf 112163608428616) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 909832137485139980) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 882786895388786708) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 1098993765584617508) (lf 4630585349)) (node (lf 30239724199943) (lf 12214255640) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813078204559) (lf 1008916279774150728) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 972888583004946506) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720907) (lf 3440993) (lf 111062620389426) (lf 86321394720907)) (node (lf 134702322573461) (lf 1117015860944044056) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882121) (lf 900825484228100160) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 11408850952) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 105564055535640) (lf 134153707094086) (lf 10182728842672787832836)) (node (lf 139100905971869) (lf 123156980039726) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585337444088922200) (lf 9298276019115222040654) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 16980549821) (lf 1098955282677268492) (lf 16980549821) (lf 16980549821))) (node (node (lf 10478020867438799912972) (lf 79170474541072) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8486430125394151096454) (lf 138552156323916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 9932890132) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178765) (lf 7453367392674450538516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 1098981670956531750) (lf 4764852231)) (node (lf 1053944579064422562) (lf 105565196386328) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410953375891) (lf 123157382692948) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332403) (lf 15838576703) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 3178861) (lf 882808888037507132) (lf 5301739535)) (node (lf 1499317) (lf 136349911810076) (lf 1499317) (lf 1499317)) (node (lf 123709622509769) (lf 1116998268757901376) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956283609) (lf 13153894408) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3691192343) (lf 1474627) (lf 118761349382226) (lf 3691192343)) (node (lf 1441222253865320508) (lf 102266795671606) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1892581) (lf 105012756471820) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 846753702739410956) (lf 2105535) (lf 2105535))) (node (node (lf 270351) (lf 119856431841296) (lf 270351) (lf 270351)) (node (lf 118760746303684) (lf 131956025983066) (lf 118760746303684) (lf 118760746303684)) (node (lf 15772246187) (lf 134153237332004) (lf 15772246187) (lf 15772246187)) (node (lf 3375385) (lf 134150351650836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1138699) (lf 3490125) (lf 118754235842598) (lf 1138699)) (node (lf 1433745) (lf 900825483422728216) (lf 1433745) (lf 1433745)) (node (lf 64327135043605) (lf 7896071254737473241142) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 891789696731021320) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9346855575561) (lf 3309941) (lf 7969939299124273365052) (lf 9346855575561)) (node (lf 67623924949035) (lf 9150404801462079504412) (lf 67623924949035) (lf 67623924949035)) (node (lf 16846119123) (lf 9298077857433082495048) (lf 16846119123) (lf 16846119123)) (node (lf 16980599003) (lf 14093533192) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330573015638421454856) (lf 16644595832) (lf 1098997064119681112) (lf 10330573015638421454856)) (node (lf 1613893) (lf 117660227125306) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 122609103093768) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 129751768203276) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 837748701165731856) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 837765193840148526) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104127639757) (lf 1098983323848310826) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490079) (lf 134148203528228) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 11945787428) (lf 90117)) (node (lf 2214830105) (lf 7527172381168909221904) (lf 2214830105) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 9298023799943902789678) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399416036) (lf 1062972119552196658) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885804043) (lf 3490127) (lf 1099008059235991590) (lf 2885804043)) (node (lf 1974465) (lf 1008911876090232856) (lf 1974465) (lf 1974465)) (node (lf 1761367) (lf 7527172402059630149686) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566740) (lf 1062926485121237000) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956877) (lf 3449251) (lf 1098981670956892220) (lf 9731956877)) (node (lf 138001394393267) (lf 7527136358968959959068) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407790235) (lf 8265105225299742343240) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 972892974139195400) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 1135009371618508858) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 138550948364346) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 6979837960) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 8707836057283482812428) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597575) (lf 3522863) (lf 972886377069330468) (lf 1597575)) (node (lf 303139) (lf 900805692213133336) (lf 303139) (lf 303139)) (node (lf 130305886871693) (lf 918839889180065856) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194319) (lf 1062957277017636932) (lf 16175194319) (lf 16175194319))) (node (node (lf 42332338626571) (lf 3539287) (lf 972870984980430890) (lf 42332338626571)) (node (lf 133603213598867) (lf 1135020364117164056) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 9150503897146556252218) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 294920) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 3473791) (lf 972885278631592004) (lf 12013723795)) (node (lf 1423205656265465914) (lf 9150548916650155622428) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 138553096503452) (lf 9150666036628746534988) (lf 138553096503452) (lf 138553096503452)) (node (lf 16980599029) (lf 666609717644263436) (lf 16980599029) (lf 16980599029))) (node (node (lf 1286173) (lf 1008923970718318659) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 123158724870216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 972882532268441612) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 1062930883167961108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 1099008059235991588) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 13825064984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998018190) (lf 963882482523619404) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200706664) (lf 1098989372571549770) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 112710479126669) (lf 3162467) (lf 11946229810) (lf 112710479126669)) (node (lf 1499191) (lf 100066027552796) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 8855355995265201438784) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528440393833) (lf 11945787400) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981046451145187332) (lf 138549404860440) (lf 1062958370959196230) (lf 10182981046451145187332)) (node (lf 1564735) (lf 12886376512) (lf 1564735) (lf 1564735)) (node (lf 17248821465) (lf 1008926169741606996) (lf 17248821465) (lf 17248821465)) (node (lf 1056879) (lf 1062926485121449996) (lf 1056879) (lf 1056879))) (node (node (lf 10805813397) (lf 702640712344371216) (lf 10805813397) (lf 10805813397)) (node (lf 57729259987013) (lf 138552290541646) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 14965588004) (lf 7315742795) (lf 7315742795)) (node (lf 3375377) (lf 8707745989688981749780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3211591) (lf 1062957271447273510) (lf 13745036271623)) (node (lf 25841409253391) (lf 117659824472088) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970752647314) (lf 1080981570393604182) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 1004421478253002834) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 3211631) (lf 891816087292264508) (lf 5301985295)) (node (lf 16711688373) (lf 900818891990171676) (lf 16711688373) (lf 16711688373)) (node (lf 123159866687688) (lf 8855419045659984740416) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056315) (lf 1098986069003108360) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 12885450816) (lf 129756868477016) (lf 14429642899)) (node (lf 17248559293) (lf 12214501430) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 115461539487826) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 7969876222341210996748) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 810743600102359056) (lf 188431) (lf 188431)) (node (lf 14497161412) (lf 136355548954736) (lf 14497161412) (lf 14497161412)) (node (lf 68726792478797) (lf 122610042732582) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522841) (lf 8707836061681529323540) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548871) (lf 3211559) (lf 891816085010481188) (lf 548871)) (node (lf 2214797329) (lf 8043699229632225706000) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710789) (lf 837769598329110582) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399366860) (lf 12617244732) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 80396297311661228071944203) (lf 3277139) (lf 882798992432857130) (lf 80396297311661228071944203)) (node (lf 63225878470707) (lf 918844280247222296) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215151126) (lf 7896125297933001785398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028069) (lf 801722100888010760) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675923) (lf 3219847) (lf 111063828348996) (lf 1543675923)) (node (lf 138001260109995) (lf 8043645193033766928412) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101288605) (lf 7896134317226884448332) (lf 15101288605) (lf 15101288605)) (node (lf 68727732084845) (lf 1062968266563715080) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 1008911880586788928) (lf 6107389979) (lf 6107389979)) (node (lf 125907840311429) (lf 12885590080) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 134153237331976) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 81366410887188) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335443) (lf 3326259) (lf 972888576092618788) (lf 1335443)) (node (lf 1400995) (lf 981870486713761816) (lf 1400995) (lf 1400995)) (node (lf 15906480269) (lf 1008911881727639616) (lf 15906480269) (lf 15906480269)) (node (lf 16040911055) (lf 909835989198389318) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932933) (lf 3293529) (lf 8707709977384637136946) (lf 42333143932933)) (node (lf 8929061900174174208146) (lf 131948912214040) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287348821) (lf 1116994970223018042) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 108856349081608) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 10939924496) (lf 1098986069003403332) (lf 14161436819)) (node (lf 139101174472891) (lf 9298275991627431346204) (lf 139101174472891) (lf 139101174472891)) (node (lf 778327) (lf 981897974504915022) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 846753699786424332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537319477269) (lf 1117015860944044099) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023060679) (lf 113263388508236) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 105013292859412) (lf 66527500755017) (lf 66527500755017)) (node (lf 3383707) (lf 97866467393556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 1062947375842476070) (lf 13221666949)) (node (lf 10994736881380318601250) (lf 15033171992) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 50033483997203) (lf 1135019268364009548) (lf 50033483997203) (lf 50033483997203)) (node (lf 1990771) (lf 14497079384) (lf 1990771) (lf 1990771))) (node (node (lf 918813498284261508) (lf 3309923) (lf 945853785262669874) (lf 918813498284261508)) (node (lf 11437512784544503578646) (lf 112160655638556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 8265069192104676802624) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872528070710259515480) (lf 891816085010481160) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 98966516703378) (lf 837759151358033948) (lf 13556842570) (lf 98966516703378)) (node (lf 516143) (lf 1474644) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1117024657037197396) (lf 843877) (lf 843877)) (node (lf 974959) (lf 6936777489418304241676) (lf 974959) (lf 974959))) (node (node (lf 103914386137229) (lf 102264245534736) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259986953) (lf 16107044948) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 1564708) (lf 16846266603) (lf 16846266603)) (node (lf 3490065) (lf 7748542319452104507412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3490121) (lf 13556596774) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 138550545711128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 1080987067951743072) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315699) (lf 1099000919121363032) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 3457393) (lf 8707773033276978577468) (lf 11745222795)) (node (lf 1531963) (lf 1008905283047260188) (lf 1531963) (lf 1531963)) (node (lf 136354476007624) (lf 9150593972437638709312) (lf 136354476007624) (lf 136354476007624)) (node (lf 8389615675) (lf 1062958370958917640) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870385950048390) (lf 13825761358) (lf 134156257230956) (lf 963870385950048390)) (node (lf 581699) (lf 136351656640566) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 105013292728328) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 7969885229540465754124) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 927840488949137424) (lf 1319067) (lf 1319067)) (node (lf 58829979639883) (lf 864790096179101742) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 909832139498405930) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440925) (lf 9003074038853966594068) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1062952873400696868) (lf 1106053)) (node (lf 6509830161) (lf 8265069165716397735952) (lf 6509830161) (lf 6509830161)) (node (lf 1495254455082893380) (lf 1080963978207559734) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7584211023) (lf 13153894463) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3391829) (lf 111062083518506) (lf 13624254603)) (node (lf 11289920815357227327522) (lf 1117002666804314136) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441748119) (lf 8855401025763917086774) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982863588) (lf 9932275720) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422740499) (lf 3416479) (lf 118760409858116) (lf 3422740499)) (node (lf 9224227824150619963546) (lf 9298023790048298139676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980385997) (lf 981896874993287244) (lf 16980385997) (lf 16980385997)) (node (lf 70926889558077) (lf 666609713080860684) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550643867) (lf 109956800512035) (lf 12550643867) (lf 12550643867)) (node (lf 1026930679425286276) (lf 131954281152576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 860280996711710732) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 1062930883167944724) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 872488965) (lf 3473719) (lf 852004) (lf 872488965)) (node (lf 1315106069256880132) (lf 1134992876326060056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 109963243061320) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 13556768842) (lf 1974385) (lf 1974385))) (node (node (lf 9887797112474236461066) (lf 3318163) (lf 7453376416366379712562) (lf 9887797112474236461066)) (node (lf 16443154611) (lf 1117010363385823256) (lf 16443154611) (lf 16443154611)) (node (lf 53332287348809) (lf 9150593969139103825978) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130743) (lf 6979633160) (lf 16712130743) (lf 16712130743))) (node (node (lf 46730922074131) (lf 1335320) (lf 118760544075846) (lf 46730922074131)) (node (lf 106115557138589) (lf 109962840309806) (lf 106115557138589) (lf 106115557138589)) (node (lf 1827031) (lf 8265123242996786741326) (lf 1827031) (lf 1827031)) (node (lf 17249050813) (lf 972854491231846412) (lf 17249050813) (lf 17249050813))) (node (node (lf 10478020867438799962132) (lf 864770297587499024) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 118211393151111) (lf 123158993305676) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044900) (lf 882810540257738772) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293449) (lf 103364025614356) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 972880879511109670) (lf 1543577607)) (node (lf 129205167055019) (lf 98967723819032) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 1080977172347093070) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896979) (lf 1564776) (lf 7986896979) (lf 7986896979))) (node (node (lf 1171471) (lf 3228009) (lf 107764756545596) (lf 1171471)) (node (lf 16577388695) (lf 119857237147676) (lf 16577388695) (lf 16577388695)) (node (lf 103972048137830297584173128) (lf 981890277923520576) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775554777) (lf 1062952873400696840) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237015) (lf 11678277678) (lf 8707836091368343273546) (lf 1237015)) (node (lf 1564847) (lf 16107602032) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 9150593984532266614870) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 7453331359479384997900) (lf 2105591) (lf 2105591))) (node (node (lf 6936696433977169445004) (lf 113259361976336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57730333745161) (lf 131955757547606) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 122609640030244) (lf 16040943787) (lf 16040943787)) (node (lf 3277077) (lf 118757188632596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 15838576678) (lf 9740205143286557491204)) (node (lf 16040452239) (lf 1008908577555300376) (lf 16040452239) (lf 16040452239)) (node (lf 64327403610181) (lf 7379562420672666271798) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867123) (lf 76968229961736) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892968591) (lf 3178869) (lf 12617318460) (lf 13892968591)) (node (lf 33539064422427) (lf 7896026204447548293148) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696389844703002650) (lf 918844280784126024) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 114248065300118170422165562) (lf 111057654333448) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 84628054144109948558278664) (lf 15033720928) (lf 1098993765584797778) (lf 84628054144109948558278664)) (node (lf 1630403) (lf 112162668904506) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 107764957872136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 115458116829196) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 1008905282241953808) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 98967724130350) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314358860) (lf 945860936517435434) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359007) (lf 311332) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 107759119400996) (lf 1597573)) (node (lf 15100813469) (lf 98966515712024) (lf 15100813469) (lf 15100813469)) (node (lf 130305886871749) (lf 981886985428484154) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 1004418178778546244) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3408215) (lf 11409358890) (lf 13624369291)) (node (lf 102816485367955) (lf 963882476215304216) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 8043681238323460374586) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 1062930883167813640) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10134659219) (lf 3359103) (lf 7969939303522319876164) (lf 10134659219)) (node (lf 68723839311931) (lf 9150503880653881835548) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553499271372) (lf 9150548943038434689100) (lf 138553499271372) (lf 138553499271372)) (node (lf 14020102025499227619388) (lf 7453151215494289850380) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12550627467) (lf 1008916274136809539) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848834) (lf 113263120072776) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274535) (lf 9395757068) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 9932423188) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 118754235842596) (lf 1409392645)) (node (lf 56628540203047) (lf 12482723864) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717199) (lf 1080973873812209736) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242088) (lf 1004421477716131914) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112709673787531) (lf 3473761) (lf 7969903264829696196658) (lf 112709673787531)) (node (lf 12685058197) (lf 1117024657037197336) (lf 12685058197) (lf 12685058197)) (node (lf 48934106505241) (lf 8265042170506912530496) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781943) (lf 972870983906312200) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980732527781374738436) (lf 117658683621400) (lf 7969939304621831503942) (lf 83418980732527781374738436)) (node (lf 864795044787683484) (lf 136351119769646) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1585320401457315872) (lf 981902372551442516) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 16980484285) (lf 846753699786440716) (lf 16980484285) (lf 16980484285))) (node (node (lf 10537361557) (lf 1008885487810838544) (lf 10537361557) (lf 10537361557)) (node (lf 8486466154191170060422) (lf 13825114190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028488) (lf 14966489108) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195149) (lf 107762072190996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 13153894438) (lf 4765048839)) (node (lf 1053937981793255562) (lf 109963242962968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605092909203) (lf 131953475846228) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 15838576735) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239499) (lf 3195245) (lf 8707746011679214305340) (lf 3154239499)) (node (lf 16711606453) (lf 138548935098396) (lf 16711606453) (lf 16711606453)) (node (lf 136904298930391) (lf 1135012667535818816) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018101) (lf 945863679390810120) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838675991) (lf 12215148598) (lf 14093713490) (lf 5838675991)) (node (lf 11806492703664705601568) (lf 105565330604086) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 105014769737770) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 8707709956493916209164) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 123154966773776) (lf 778273) (lf 778273)) (node (lf 118760746303684) (lf 136354072559706) (lf 118760746303684) (lf 118760746303684)) (node (lf 9224444023324234301610) (lf 122608700391462) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408153) (lf 7969939277134040809492) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006739467) (lf 3359055) (lf 1062968266563715110) (lf 1006739467)) (node (lf 1974447) (lf 927847081589604376) (lf 1974447) (lf 1974447)) (node (lf 12544308436063486623812) (lf 8265006136212335362102) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13724936103172250681444) (lf 909804095508938760) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 18143082815497) (lf 3342709) (lf 9002956967253887303740) (lf 18143082815497)) (node (lf 94905178124558541550665754) (lf 7084387479601361141788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 963880277192114248) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 14496235528) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330573015638421438472) (lf 16912769148) (lf 9003074076237361938520) (lf 10330573015638421438472)) (node (lf 46734412161093) (lf 119859250413626) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1564680) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 134149814779916) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 864770298930003984) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 9150422825756193669166) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091621) (lf 882810542271004722) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522847) (lf 11408850980) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 945853783786012708) (lf 155653)) (node (lf 2214830097) (lf 8265042144118633463824) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 8265042160611307880494) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080994218402152652) (lf 1098983324385181746) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5033287691) (lf 3539279) (lf 97867943788586) (lf 5033287691)) (node (lf 1974417) (lf 1080969471201902616) (lf 1974417) (lf 1974417)) (node (lf 48934106587207) (lf 900819986669961270) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028083) (lf 1098955282677071880) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715085) (lf 3506553) (lf 108864805060676) (lf 10805715085)) (node (lf 103916399583387) (lf 7600923335263932383260) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 9150548940839411433544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 115455700910088) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 900825489529700416) (lf 6107144219) (lf 6107144219)) (node (lf 125907840344261) (lf 109964048269376) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 12818645000) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 9002983962463372509196) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204363) (lf 3162419) (lf 108858631045156) (lf 1204363)) (node (lf 319523) (lf 927827290380009496) (lf 319523) (lf 319523)) (node (lf 15906480325) (lf 105565196550208) (lf 15906480325) (lf 15906480325)) (node (lf 16175194287) (lf 1062972120760156228) (lf 16175194287) (lf 16175194287))) (node (node (lf 42333143932939) (lf 3178841) (lf 9002983978956046925866) (lf 42333143932939)) (node (lf 6863008549520194945170) (lf 117653516222488) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 9298077849736501100602) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 118753161674760) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 3506559) (lf 8707836088069808390212) (lf 14161207443)) (node (lf 1423205656064114716) (lf 9150566931048665137180) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 138553499156636) (lf 9298239989218691383372) (lf 138553499156636) (lf 138553499156636)) (node (lf 16980599021) (lf 8707529812508821061644) (lf 16980599021) (lf 16980599021))) (node (node (lf 15944730714125) (lf 1008926174237950042) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 131954818023496) (lf 118211393167559) (lf 118211393167559)) (node (lf 135255904018630) (lf 105012756545548) (lf 135255904018630) (lf 135255904018630)) (node (lf 3326211) (lf 1098959680723795988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 11408850982) (lf 4630814725)) (node (lf 1400875) (lf 688152) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 981896881033134156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 1099000918181838922) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479093893) (lf 3195235) (lf 129754318340146) (lf 112710479093893)) (node (lf 30239992635415) (lf 102265050841116) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 9150503900445091135552) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926621122665) (lf 97863514603528) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 99516339626131) (lf 10469269532) (lf 1098987168515031110) (lf 99516339626131)) (node (lf 532543) (lf 13423247432) (lf 532543) (lf 532543)) (node (lf 15101272225) (lf 1080987063388209236) (lf 15101272225) (lf 15101272225)) (node (lf 1056863) (lf 1098955282677284876) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638221) (lf 95667175669776) (lf 103914654638221) (lf 103914654638221)) (node (lf 40136939708425) (lf 14362001492) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 105015977410596) (lf 7315742763) (lf 7315742763)) (node (lf 3408145) (lf 9002893894868871446548) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133315338247) (lf 3227975) (lf 1098986069003108390) (lf 40133315338247)) (node (lf 61026049810471) (lf 119858847760408) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 1135024765922148438) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 1062964973599031378) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 3285391) (lf 8707755018878469062716) (lf 9731956875)) (node (lf 2039989) (lf 918833290499686428) (lf 2039989) (lf 2039989)) (node (lf 136354476007638) (lf 9150566950839874437184) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615731) (lf 13288128520) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159239) (lf 13423108168) (lf 134154915053656) (lf 12282159239)) (node (lf 1581217) (lf 117659958689846) (lf 1581217) (lf 1581217)) (node (lf 1892547) (lf 12818645087) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 882782499758440460) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 864790094165835792) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 129757338239014) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277083) (lf 9002983966861419020308) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 12616957988) (lf 155659)) (node (lf 4362346521) (lf 9150503874056812068880) (lf 4362346521) (lf 4362346521)) (node (lf 42336231399437) (lf 864791196093382710) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 105015977771068) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3293523) (lf 108863060230186) (lf 9597722763)) (node (lf 63225610002451) (lf 109956800512024) (lf 63225610002451) (lf 63225610002451)) (node (lf 103367511432038939215052822) (lf 981884780365381686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028021) (lf 846758097832804360) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1812111379) (lf 3244411) (lf 7748542345840383574084) (lf 1812111379)) (node (lf 7010609527555859234970) (lf 8265006121918684200988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980336845) (lf 8043708269816829296716) (lf 16980336845) (lf 16980336845)) (node (lf 68727732084797) (lf 1098997064119549960) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85232590957988797898440714) (lf 1080969471201927232) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1026932878649893058) (lf 117660629778496) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676933) (lf 860268902083624972) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 882786895388770324) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3359031) (lf 1098989367538040868) (lf 1597587)) (node (lf 1466531) (lf 1008892084880637976) (lf 1466531) (lf 1466531)) (node (lf 1062962225558880396) (lf 1080969475765698624) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 13288333382) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 107764085456946) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 136347495596056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106603593) (lf 1135009369000935482) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130803) (lf 111055640772616) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 864770297789153296) (lf 9003074065242245660740) (lf 7748434236364146507923)) (node (lf 103916399665309) (lf 12081020974) (lf 103916399665309) (lf 103916399665309)) (node (lf 778319) (lf 1008919572671791182) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 882782497342259212) (lf 17249050869) (lf 17249050869))) (node (node (lf 33537050976269) (lf 702640708586242064) (lf 33537050976269) (lf 33537050976269)) (node (lf 118210990497927) (lf 13690896460) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642341) (lf 122605478920212) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178761) (lf 7969795161945964691476) (lf 3178761) (lf 3178761)))) (node (node (node (lf 107762072780933) (lf 3473729) (lf 882808885621522470) (lf 107762072780933)) (node (lf 10994736874783047434250) (lf 16107044888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222141603906) (lf 113261777944654) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255348851) (lf 14496292952) (lf 8255348851) (lf 8255348851))) (node (node (lf 918820095555379338) (lf 3342691) (lf 1062947375842918450) (lf 918820095555379338)) (node (lf 11437512784544503480342) (lf 113260167282716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287234073) (lf 8855365002464456196160) (lf 53332287234073) (lf 53332287234073)) (node (lf 13872496543863466164312) (lf 12616957960) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 98966046916740) (lf 864780749122306076) (lf 129755928952906) (lf 98966046916740)) (node (lf 1581247) (lf 14362771542) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 1135043453861691476) (lf 876645) (lf 876645)) (node (lf 909407) (lf 97865930522636) (lf 909407) (lf 909407))) (node (node (lf 10537312397) (lf 105562780467216) (lf 10537312397) (lf 10537312397)) (node (lf 57730333745221) (lf 16643981396) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 778276) (lf 15906726091) (lf 15906726091)) (node (lf 3522833) (lf 909808495569223700) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9739988966106397196292) (lf 3162443) (lf 14093533222) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 864791188308672536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158341) (lf 1135030263480287328) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 134153237332072) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 3482023) (lf 9002920938456868274236) (lf 13892706443)) (node (lf 33539064487979) (lf 1080962877085319196) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 9298167925027583557696) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 1098987168514752520) (lf 8255332411) (lf 8255332411))) (node (node (lf 13745439023113) (lf 1335380) (lf 972892975212986450) (lf 13745439023113)) (node (lf 614467) (lf 138550679928886) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 12818087944) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 891789699013197836) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 98965710864400) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 900818893198131246) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429734148749317144652) (lf 12819185706) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3473693) (lf 103358119854116) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 13153894436) (lf 1138821)) (node (lf 6510092321) (lf 1116971880478834704) (lf 6510092321) (lf 6510092321)) (node (lf 1495237412451287052) (lf 864793395116638266) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584210991) (lf 13154902084) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3424597) (lf 7969903260431649685546) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 1135017065582231576) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415303) (lf 7379562422871689527354) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513076) (lf 945837291111350280) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3422773267) (lf 3441021) (lf 13154189380) (lf 3422773267)) (node (lf 9224227823600260169882) (lf 900805693018800156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101173917) (lf 1117004865827668044) (lf 15101173917) (lf 15101173917)) (node (lf 70926889492541) (lf 666609713215078412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14698127515) (lf 109962102210632) (lf 14698127515) (lf 14698127515)) (node (lf 1026932878448541828) (lf 136352327729216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 860285394758287372) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 1098959680723779604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 15838576676) (lf 1409359877)) (node (lf 1315106069256880132) (lf 11677319192) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339913230) (lf 963880283500363848) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 14966931530) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797112474035109892) (lf 3375457) (lf 108863597101106) (lf 9887797112474035109892)) (node (lf 103915996995733) (lf 1135024762163740696) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769431) (lf 9298276008120105762874) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 129749620146184) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190509587) (lf 548888) (lf 13288407110) (lf 46731190509587)) (node (lf 139101174472885) (lf 112161863598126) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827023) (lf 8855419053356566134862) (lf 1827023) (lf 1827023)) (node (lf 16980549869) (lf 76972793561100) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478020867438799962124) (lf 918813493921251344) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489772093634) (lf 131955086458956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160193960349040712) (lf 909832138022010900) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326217) (lf 7969840197942238478356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 103361072824358) (lf 2617319431)) (node (lf 129205167022219) (lf 864786790262095896) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222074355730) (lf 117659824472148) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896947) (lf 852063) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973579) (lf 3309929) (lf 7748515319844572790844) (lf 1140973579)) (node (lf 1107989974220161174) (lf 123155772080156) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103971162662587912732344344) (lf 1008911876090396736) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130805) (lf 1098981670956531720) (lf 16712130805) (lf 16712130805))) (node (node (lf 1677910035) (lf 1474595) (lf 9002983996548232970314) (lf 1677910035)) (node (lf 1581121) (lf 16644472952) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 9298276023513268551766) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 103363488743436) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 9664364560) (lf 270363) (lf 270363)) (node (lf 12101532535098123534404) (lf 136353804124246) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16846250187) (lf 12818645028) (lf 16846250187) (lf 16846250187)) (node (lf 3293461) (lf 9932963860) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205143287027277830) (lf 3375437) (lf 16375513126) (lf 9740205143287027277830)) (node (lf 1071961176664260750) (lf 1116994970222805016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 7527136373262611120182) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306159701) (lf 801717702841434120) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7600842263877932630150) (lf 3195253) (lf 129754989428796) (lf 7600842263877932630150)) (node (lf 67624059232299) (lf 8264961085922410414108) (lf 67624059232299) (lf 67624059232299)) (node (lf 12765696389844702937114) (lf 8265060189303468556360) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599027) (lf 1062960569982205960) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573015638421454868) (lf 16107462768) (lf 9003074072938827055186) (lf 10330573015638421454868)) (node (lf 1663171) (lf 113262180548666) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 122608700391432) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 118756651761676) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 1080962876280012816) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 981883686490947630) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 972882534281707562) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440927) (lf 118753161691172) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 1062957271447273508) (lf 1138823)) (node (lf 15100813457) (lf 819740897712504856) (lf 15100813457) (lf 15100813457)) (node (lf 112713566560397) (lf 1008908583192756282) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 972885284470063172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624500363) (lf 3424599) (lf 129753781469226) (lf 13624500363)) (node (lf 133603213615283) (lf 1117004865827602456) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 8265042167208377647162) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982748852) (lf 1098959680723648520) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10403094675) (lf 3383707) (lf 945863680867319876) (lf 10403094675)) (node (lf 68723570860061) (lf 9150512887853136592924) (lf 68723570860061) (lf 68723570860061)) (node (lf 123159933714588) (lf 9298122895628379537484) (lf 123159933714588) (lf 123159933714588)) (node (lf 14020102025499227553852) (lf 81373255860236) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14698111115) (lf 1135017068199903304) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 13422461000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798631) (lf 12818939916) (lf 7986798631) (lf 7986798631)) (node (lf 3260675) (lf 945837291111497748) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 1062968266563715108) (lf 2483134469)) (node (lf 56628540137479) (lf 12885426200) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071978770998051014) (lf 1135017069340753992) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792662171752) (lf 111063493050442) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 112710479093899) (lf 3490145) (lf 909824988243640370) (lf 112710479093899)) (node (lf 16443220149) (lf 1135043453861691416) (lf 16443220149) (lf 16443220149)) (node (lf 66526426882073) (lf 8855337980866691924032) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 93465468026888) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046451145187346) (lf 119857706909720) (lf 972886378143219782) (lf 10182981046451145187346)) (node (lf 1135012671898730676) (lf 138550143057966) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12987084341976450662432) (lf 1008923970718318676) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445872513900345131196) (lf 891789696731234316) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186381) (lf 85771570872336) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486466157489704943750) (lf 123159127523406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 945860935041040404) (lf 1925227) (lf 1925227)) (node (lf 3244301) (lf 7748515297854340235284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 945863679390810150) (lf 13355835527)) (node (lf 1053944578863022218) (lf 112162266251288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089990970954113218) (lf 138550545711188) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 15839518828) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 3244397) (lf 9002893916859104002108) (lf 5301723147)) (node (lf 1581239) (lf 7084333436405832597532) (lf 1581239) (lf 1581239)) (node (lf 136903762043081) (lf 8855401031261475225664) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114393) (lf 972885277557686280) (lf 16712114393) (lf 16712114393))) (node (node (lf 3691175955) (lf 12483584058) (lf 129756465823826) (lf 3691175955)) (node (lf 11806492703664705601568) (lf 109963377180726) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990885) (lf 105015306608690) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 9002857861673805905932) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 131951059927056) (lf 221207) (lf 221207)) (node (lf 13490503876) (lf 131956428636256) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 122608834625574) (lf 1941613) (lf 1941613)) (node (lf 3424537) (lf 945837292588253204) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1812045835) (lf 3408207) (lf 1098997064119549990) (lf 1812045835)) (node (lf 12953444497) (lf 105558753935384) (lf 12953444497) (lf 12953444497)) (node (lf 12544182333624451366932) (lf 8855301946572114755638) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13724936103172250681428) (lf 9395339272) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 972880880585080892) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 837755298235498524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16846119115) (lf 981894675970031688) (lf 16846119115) (lf 16846119115)) (node (lf 16846315739) (lf 851976) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 12080283683) (lf 1099008059235991656) (lf 1269787)) (node (lf 97926681115943860034904130) (lf 123157785346106) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 778248) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 7969939272735994298380) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 8265006115321614434320) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 864786791604420654) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057823949) (lf 1004410480989077554) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178789) (lf 972870983906312228) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 97863514603556) (lf 90119)) (node (lf 4362346525) (lf 918813494458548240) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 918829987132964910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416012) (lf 12616982588) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 2885902347) (lf 3162451) (lf 103365502009386) (lf 2885902347)) (node (lf 131954281660560) (lf 1116998268757737496) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151174) (lf 8265042165009354391606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641320629) (lf 81366276538376) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 87970662170764) (lf 3539321) (lf 7969885260326791331908) (lf 87970662170764)) (node (lf 138001394393259) (lf 864776895999770652) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101288653) (lf 8265123239698251857992) (lf 15101288653) (lf 15101288653)) (node (lf 9298289549712696230074) (lf 1098993765584617480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 105564055699520) (lf 3959644179) (lf 3959644179)) (node (lf 112713432342661) (lf 112163071557696) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 129755190755336) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 1062926485121990668) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335435) (lf 3227955) (lf 1062958370958917668) (lf 1335435)) (node (lf 352291) (lf 85767544340504) (lf 352291) (lf 352291)) (node (lf 13758931085) (lf 963875885453852736) (lf 13758931085) (lf 13758931085)) (node (lf 16040943823) (lf 1098986074036666436) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559941) (lf 3211609) (lf 1098971775352242218) (lf 15944059559941)) (node (lf 8929061901273753084066) (lf 119852807913496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 981886979388637242) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 6979616776) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 3539327) (lf 9002983993249698086980) (lf 12013756563)) (node (lf 1423205656265465884) (lf 8855446047466539712540) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 794719) (lf 9298276018015710412876) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 9002677717688710758412) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537051025429) (lf 1080987066810892384) (lf 33537051025429) (lf 33537051025429)) (node (lf 127007486189767) (lf 136352864600136) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 1062954524816015372) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 93468420816916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 972870983906312230) (lf 10000375941)) (node (lf 32438747488267) (lf 14362001432) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 1008918478797406284) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 14094426194) (lf 17248952557) (lf 17248952557))) (node (node (lf 702640716170477700) (lf 3228003) (lf 134152364916786) (lf 702640716170477700)) (node (lf 65424633258023) (lf 105563585773596) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972287513) (lf 9298077853035035983936) (lf 48933972287513) (lf 48933972287513)) (node (lf 66528306077785) (lf 1062947375842476040) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99516339626117) (lf 10940022812) (lf 115462277578826) (lf 99516339626117)) (node (lf 516155) (lf 13691682892) (lf 516155) (lf 516155)) (node (lf 141302345441441) (lf 1117015860944044116) (lf 141302345441441) (lf 141302345441441)) (node (lf 1007735) (lf 93467883945996) (lf 1007735) (lf 1007735))) (node (node (lf 10805813389) (lf 12080775184) (lf 10805813389) (lf 10805813389)) (node (lf 57730333745223) (lf 14630469716) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181262891) (lf 107764957872164) (lf 7181262891) (lf 7181262891)) (node (lf 3440913) (lf 108861583835156) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852209159) (lf 3293511) (lf 13288128550) (lf 40133852209159)) (node (lf 61026049810447) (lf 123157382692888) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933972369477) (lf 1008926175378800730) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 1062972121699680338) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 3375473) (lf 111063291478076) (lf 9731956871)) (node (lf 2040001) (lf 98966516170780) (lf 2040001) (lf 2040001)) (node (lf 136354006221000) (lf 9298140903429819285568) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615723) (lf 972886377069330440) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 13423370312) (lf 15838576744) (lf 14429642887)) (node (lf 17248559265) (lf 123157516910646) (lf 17248559265) (lf 17248559265)) (node (lf 1892515) (lf 129755190755423) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 9002893890470824935436) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 900818891184865296) (lf 778255) (lf 778255)) (node (lf 50033081294923) (lf 138555109113976) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 134155384815654) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375389) (lf 1062930883168501780) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 972880879511109668) (lf 548875)) (node (lf 6509830169) (lf 9298077826646756917264) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710733) (lf 100067638411318) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211051) (lf 909834889686761540) (lf 7584211051) (lf 7584211051))) (node (node (lf 10403029131) (lf 3342675) (lf 891806191687614506) (lf 10403029131)) (node (lf 63225878437907) (lf 963880277192015896) (lf 63225878437907) (lf 63225878437907)) (node (lf 119311441748167) (lf 1116992771199762486) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641205941) (lf 882786895388639240) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 3375485) (lf 909834883848290372) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 8855301932278463594524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14698520733) (lf 8265069198701746569292) (lf 14698520733) (lf 14698520733)) (node (lf 68727732019261) (lf 129749620686856) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361555) (lf 1116998271643877440) (lf 10537361555) (lf 10537361555)) (node (lf 918844288368394372) (lf 119859653066816) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443547845) (lf 122604942032908) (lf 16443547845) (lf 16443547845)) (node (lf 17248952513) (lf 9932406804) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 14093533220) (lf 7158066364012550996100)) (node (lf 160531180961796) (lf 1080949679992307736) (lf 160531180961796) (lf 160531180961796)) (node (lf 1695823) (lf 1135012671294242880) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 13556596799) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 7748515314347014651954) (lf 81000833945388945089052676)) (node (lf 12685058227) (lf 138546787287064) (lf 12685058227) (lf 12685058227)) (node (lf 66526426882133) (lf 9150566947541339553850) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 311304) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 89620666875928) (lf 111063962566726) (lf 1220629)) (node (lf 139100906021045) (lf 102266258800686) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843423) (lf 1117005965339295822) (lf 1843423) (lf 1843423)) (node (lf 17249050861) (lf 891789696731217932) (lf 17249050861) (lf 17249050861))) (node (node (lf 85835946946058649289785356) (lf 9663873040) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127007083520135) (lf 117661435084876) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129454227529) (lf 860280997248581652) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211529) (lf 8707664924895688933396) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3506497) (lf 891816085010481190) (lf 1105927)) (node (lf 10994736881380117200906) (lf 16643981336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102157552558725185994768402) (lf 981897980544761934) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 14967046232) (lf 7852679251) (lf 7852679251))) (node (node (lf 918820095354028164) (lf 3178857) (lf 7305793462074738245692) (lf 918820095354028164)) (node (lf 12282388631) (lf 10469670940) (lf 12282388631) (lf 12282388631)) (node (lf 66526963769369) (lf 9150512907644345892928) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872528070710259417176) (lf 972880879511109640) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 810733704834072708) (lf 900809546141335580) (lf 134153975529546) (lf 810733704834072708)) (node (lf 1564859) (lf 14631207002) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 8265123247394833252438) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 7969795157547918180364) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12684861589) (lf 109960827043856) (lf 12684861589) (lf 12684861589)) (node (lf 48933166948361) (lf 16912449620) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 1826852) (lf 15906726059) (lf 15906726059)) (node (lf 3178773) (lf 8707773011286746021908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 14496235558) (lf 79791760533807327459983364)) (node (lf 11745452175) (lf 100061195714584) (lf 11745452175) (lf 11745452175)) (node (lf 46734814781461) (lf 837769591886659638) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1099008064269221996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 3506545) (lf 115461338054716) (lf 11745222791)) (node (lf 33539064487963) (lf 7084369465202851627036) (lf 33539064487963) (lf 33539064487963)) (node (lf 50033349713947) (lf 9150666030031676768320) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255266875) (lf 13556596744) (lf 8255266875) (lf 8255266875))) (node (node (lf 18143619751945) (lf 14362632278) (lf 8707836095766389784658) (lf 18143619751945)) (node (lf 680003) (lf 105565599039546) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 14965587976) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 8707754992490189996044) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 963869285968166928) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 918833291707645998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314408012) (lf 11409285162) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3490077) (lf 107756703236132) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 945863679390810148) (lf 1204357)) (node (lf 10805813393) (lf 1134986279256752144) (lf 10805813393) (lf 10805813393)) (node (lf 1495254455082844172) (lf 900822192135667770) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7449960495) (lf 13154115652) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624270987) (lf 3539285) (lf 115460130095146) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 927853678659469336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441649815) (lf 864793388674187322) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863540) (lf 972858889278226440) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5570256915) (lf 3506557) (lf 129755526299716) (lf 5570256915)) (node (lf 1548349) (lf 8265042150715703230492) (lf 1548349) (lf 1548349)) (node (lf 16980385949) (lf 1135019264605585484) (lf 16980385949) (lf 16980385949)) (node (lf 68727329366077) (lf 6567707499954620760076) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 981894680869027912) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 882810539720867852) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 801722100888158228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 16375513124) (lf 2483101701)) (node (lf 1315106069256880132) (lf 1474584) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 981894682009878600) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 1004418179181199434) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887797112474236461060) (lf 3408225) (lf 8707755013380910923826) (lf 9887797112474236461060)) (node (lf 134702859460787) (lf 1080987063388209176) (lf 134702859460787) (lf 134702859460787)) (node (lf 53332287348761) (lf 7527172407557188288576) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 909820588183601160) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 1597464) (lf 129755660517446) (lf 46731190542357)) (node (lf 139101174472861) (lf 11677630510) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 8855446074954330406990) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 1062926485121433612) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478020865789331144716) (lf 927820693310210064) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7896134315035445444742) (lf 136353133035596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757368004680) (lf 12819005460) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457291) (lf 9002857866071852417044) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 1062952873400696870) (lf 4764803079)) (node (lf 837765199679471754) (lf 102266661453848) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361377491) (lf 119858847760468) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332435) (lf 1826920) (lf 8255332435) (lf 8255332435))) (node (node (lf 3154255887) (lf 3342697) (lf 7969876248729490063420) (lf 3154255887)) (node (lf 12953510069) (lf 131951865233436) (lf 12953510069) (lf 12953510069)) (node (lf 103972048137830297584173080) (lf 1080969471202066496) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16712130777) (lf 891820483057057800) (lf 16712130777) (lf 16712130777))) (node (node (lf 1677910023) (lf 1474723) (lf 1098989367538286666) (lf 1677910023)) (node (lf 1441187619047702560) (lf 16912908412) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 106994141370981130044981282) (lf 9150666047623862812768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 7969840193544191967244) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 117657408552976) (lf 270359) (lf 270359)) (node (lf 119310502125765) (lf 138552827412566) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250155) (lf 129757338239012) (lf 16846250155) (lf 16846250155)) (node (lf 3326229) (lf 129752305074196) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205143287027277828) (lf 3391821) (lf 1098993765584617510) (lf 9740205143287027277828)) (node (lf 1581231) (lf 1135009369000722456) (lf 1581231) (lf 1581231)) (node (lf 64327403610133) (lf 864791189650931766) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867093) (lf 882782497342062600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 3277173) (lf 134153036005436) (lf 1187857)) (node (lf 32439015923739) (lf 8855256896282189807644) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698569931) (lf 9150503904843137646664) (lf 14698569931) (lf 14698569931)) (node (lf 16980599019) (lf 1098989367538040840) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573011789929414664) (lf 16644333688) (lf 1062968266563846232) (lf 10330573011789929414664)) (node (lf 1728707) (lf 12482936890) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 111063492804616) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 9396092940) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 7527109330774125920272) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 1008905284255219758) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057873101) (lf 1062954526829281322) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473695) (lf 129749620146212) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1098986069003108388) (lf 1204359)) (node (lf 15101075617) (lf 837755296490422296) (lf 15101075617) (lf 15101075617)) (node (lf 15906480331) (lf 1080966177230815290) (lf 15906480331) (lf 15906480331)) (node (lf 16175194347) (lf 1004421477313478724) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 3473751) (lf 134151828045866) (lf 1155085)) (node (lf 102816619585683) (lf 1008919572671741976) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 7896125300132025040954) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 103358119837704) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 3408255) (lf 8707809066472044118084) (lf 12013707411)) (node (lf 68723839311901) (lf 1116978477548601372) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553499271324) (lf 9150566957436944203852) (lf 138553499271324) (lf 138553499271324)) (node (lf 14020102025498824900668) (lf 7748299120674179547148) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 14698373275) (lf 1080976071694614604) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 117661166649416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 9396019212) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 972858889278373908) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 129749620686884) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 13422362648) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 999912930287337614) (lf 927853685504589900) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723052) (lf 1062960575552520266) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720901) (lf 3514795) (lf 115460666966066) (lf 86321394720901)) (node (lf 16443154581) (lf 95667980976156) (lf 16443154581) (lf 16443154581)) (node (lf 53332287332425) (lf 9150485886046581620800) (lf 53332287332425) (lf 53332287332425)) (node (lf 9150697582724241866934) (lf 1062942977795899400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981044251920580612) (lf 136350381572120) (lf 8707836089169320017990) (lf 10182981044251920580612)) (node (lf 1135012671898730652) (lf 12215287862) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1585337444088922144) (lf 1117010363385823316) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056891) (lf 9395552268) (lf 1056891) (lf 1056891))) (node (node (lf 10537361549) (lf 810733704497561616) (lf 10537361549) (lf 10537361549)) (node (lf 1646665) (lf 131955220676686) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 105013293416468) (lf 7449976939) (lf 7449976939)) (node (lf 3293453) (lf 7969876226739257507860) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 972885277557686310) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 113261777895448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981902380672499858) (lf 981902378591273046) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 16376127604) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 3260781) (lf 108864268189756) (lf 3154239495)) (node (lf 2039991) (lf 819754098697355292) (lf 2039991) (lf 2039991)) (node (lf 136904298930377) (lf 9150548936441364922432) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018073) (lf 107759119400968) (lf 17249018073) (lf 17249018073))) (node (node (lf 5838921751) (lf 12482797626) (lf 134154512400466) (lf 5838921751)) (node (lf 1441222253865320480) (lf 112162400469046) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876131) (lf 107764958093380) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 107761535320076) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 136349106503696) (lf 221199) (lf 221199)) (node (lf 118760746303684) (lf 136354475212896) (lf 118760746303684) (lf 118760746303684)) (node (lf 68727060930667) (lf 1564710) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473689) (lf 9002956945263654748180) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2885787659) (lf 3440975) (lf 129749620686886) (lf 2885787659)) (node (lf 16174817455) (lf 963875879145439256) (lf 16174817455) (lf 16174817455)) (node (lf 12544308436063486623764) (lf 9150449851752004452406) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13724918087124272316500) (lf 972854491231649800) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1224996691971784716) (lf 3375481) (lf 9002983988851651575868) (lf 1224996691971784716)) (node (lf 103916399648939) (lf 9150422815860589019164) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698504347) (lf 1008916274136907848) (lf 14698504347) (lf 14698504347)) (node (lf 16846315707) (lf 15838576648) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 1008906383028650038) (lf 1946378259) (lf 1946378259)) (node (lf 97926681079912863791333380) (lf 131953878499386) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1826824) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 9002956940865608237068) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191210140627507527822) (lf 8855301925681393827856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 8265006131814288850990) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091597) (lf 12819251250) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195173) (lf 846774590507466788) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p39400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c83b4fa59f3a3e9282ec26f012a096a7edc7d511f123462c688d09f7f17d42fd857281df08b437d86f5055903ae07780eb005d0e061b483808a7b149c3bf853c9f7b3efc234847708e63ef27dfcfdb08e211b47df4fdb9fb611e488d446186ee11827ced2af1f3a11e482e52af88e211b47cc52ad840e0c640c181b2a23b11e4238911ca5571ddc260929f041223040d987f190a61fc2954c21525354a9e0c586f1089213ca829c6fb061d150629385409f3f3e7c82981ad1e814a9626484c1095e2ac2951c6210c3e15ca950c8b91203240c480529f8a4e082429e4cdd99ba335a890ced11d0206b474c4cdd99ba11246714fc59f8a449c2359120a0ef0da4021813f118e0e02230c66d08c12e065c08ad8a0cb14cc35c83ab09493e967d2907708de419294ecfb721f611bc86e44618256118294dc5270efe14f490d835ca5330dd42ec857297032e5418c8b80a37b011c8de51d78092475a188c34f06210e5620c8394a52f048423152958a6614bc2725293855a00bc128819b06254a46298853308b90a561148294a51f2f542248bdaa51b0ddc0908460a5171bec18852898b8a089c8f752158f064852943c37708c14a162cc80570b6e4a0e039928191aa1ece45987b2a4ff035c136527d8b3a1954163855704861e9c4664313869e0c4a93dc34f0df60c4a93cc5d9013a0972938d271224549de2bd85b6a27b18b43148572a247089c03f824e8a931e342a45107a27a448c1e59106a27b0f441e2913c9a0713446815275897a12dc25d8d08a4e70f442bd8380a4e3204c3dc526f807e49aa936c2270112093a935c58107052176459885ca4d30444020847123a6499e8e4813e8fab22cc3ea52658e721a5a463c85f0faf21143eb481b8ab615743834817898214f2220c52f01d211023e4c2130ef6149c30a834b01ae0bac45a88bb123a23b43f9881b12361f24475926304da03fc080863f0c8209142cd805500fe00cc2e28577049e206440b88b311fa1e84463880d0022155c121815d0d5207a43a7817d0dc60c4a931c6150696035c135435b8ee60d6a930c5270ef614fa92fc37f0bce16d292ec0370465496e2bf87170be149662c185c5044e01fc8f6824d24af204c3fe5255a4621e043b4525386e614d429983bca4971e44925525182e211dc09f524f81120932412c909104949365d985e717c1492e297821f0a914926074810688cb04ac23242cb86920b2a037c03906fe01bc923c7af10ad48661a29218a48b00e41bf524386e6017407983bca483444c2088f74a47f024c200523d88b234aa91dc5330c1600bc0c781fea473247440d523783e207f408352358a4e14fc0d89233916e1fa648987e8a35b1dec2938613086a19048d6887aa4631bdc37a857281a3174431840cd819a0054068522f8126100a911d22d222e488c885522da45a10342058f78a45b45342088f70a4573b64914ceff08163bba913c1df01fd48960c284f4a447103c2058f5ea36b14d407991b4a443024c202521f9db23bfc2088e7ca43b149c10a92190a7e486e42788bd917e22f290cc21506bd485e378818b05f51c0e1a78703242b187c3b452138a620d3c3828768a42319b409582a8a41f19742b986af0d3147be2ab91ef0be1483623c810f028108d62be8234a417167c02d83a0a41308cc903c071240b1ffc3d7c90b0f5d480e0d1920189da47fe3848522a3fb1bec3b451fb83a2033a8fcc5ef23ef237440051f582ea47ce44c891d0fb147c63cb8854a3df236448488c2a3db088c01e8236a3d7170c2f651e98b8a17b28f3c30503fd47961bf85f123c7216446ec8fd11b9478638b8680a3bf068c0a451dd8bc216d23d1c85d0f46476e40282328f3f1e7c47b868090db21b44848854a3b316140218479070515be2b7855d23af109c1ca51d588e204440a051d38b0e08da8e8c6bd02d2128a8e7c209239b07a429e87f3123a22d28e5c1412393200c3e9c8e50fa5471e43689090f7147160248390a387056c352817923831b3c8dfc7e1117e24120a8c34902b21a9c16686cf105a247447f414b82a2005c0a551bd8122031a8ddc52f0a9117ce1ba91ba8bdf17cc2a685eea377176404e8402a3731c0c18751b78aa216d28d3c11d023607fa404d1a7101146d63178440871f0dc41c751b380be00ba8c2c22d05724612408c53508811e9e3d38810a363203c433c8b310cd46be3a78641123646b648e88e6a3572424436486186e20e523cbc79710c146a643091a79212233a8cec3712339204e484881291171e7c44551a58b320e7a468c42507291e6e3cd88d0a34716dc2a9867890c71e6c431439386e20e4a8d0c5f1233f21b448488d89017242c405519d8b1e0e520a7c11f029d466e405890b102946663ba86caa32f24244044827904e465647e8816a327166c2db51918242053a8c7c8bb231b23b43e4460b82c6059c01746078c16156c303518b82ca058401747ab81ae04021aec34506b91ea630a877b0a52035c109853f116a22ec3d587a9115a1f2447584f501fe103c31f5189812a09bc12f469d8562047c15446978d3a157434b5187898613042558ab2a30b047c33182a8a30706440ca8404a1a310448684ee787860f441e68ee68467088c119517f809245fa789d181230600cc01b8f12a3074604743803d1ce1460601a803b008239ca8bfc41d0729) (ReplayFast.packedGroup 6 0x163c1c953398ee64cde1ae871d266b2394424533380d60402998c79b0f754cbe10b80c324914cb610a92eaa5c34b8431f532b842601ac26693298a824ae40bc530f8c2a4c3a993c049071d4c3e3be930ea64b077c9885323900e217a990d18f0a814c7e37883e709e94c760718434a6371c142825319826e05d298bd18d01fd4c56355815f09194ba630992e8a627035c988c35d25e203fa151c6ff032e0a8c18a530fa5ea4c36971863ea6171fac3ee8174a61322b43f349198e3a1fc63f88918a5a34b4407f5307831613d2958d2b10a7d489e91381b4a60b189432453038b1a0e32980c15b02f14bfe2389110a5fb07d408352fb830a1ba427a52f98b064bde9618743a3ee17c2321c3a5087d18f632187430c794bd610392f38efa0d72978c7cb109d4bbe3bf835ca5db48cc0da52eb8efe0d7490d853ea5d3036421952e791d61902972c093019d4b8e42888f08fb71fa43ed52e1a5ae150296fc7e1109d4b760c286e925b7112427952d98a7e4b5e45e88eea5ab11e480a5269a4d20402969c87b0f854b468c687eca59f222c42d52cd8dd213ca965c40d20294ac638e92a791ca22da949d2c5250b463c080527f82b605d293ec3bd07b949ce04a809d10211fd63d087f4a4df07a4464526b81fe18fc934c7cd11e1497e3118442a4a31614958524f8c461922922c3a5094948d606c8100a44b1dc42a0521d83021e5290ac12b0cda0aaa906c71b0afe1c723e4c34f0f9148262bb925ea3cb08b494951cf8a4e473a8e9c36923c9468e2bc91a2a387089493e51a587964a127e2c209246901be1b4806e924f00dc9044925897a470a491cfbd1f89248601a9250902f1ddc40b491f8b0e478248ec3452439246e29492a6922710449374911807249ca486c6f724290e561ba839492170d2c93f435b868a0d6a484c22324d1240e1b4926a91fb0da492248f78b8e493a476c529244922fe1b591a4916701048e948b18b0e08ca11ac2230469214e021920c852308a4148422f844608ba1afc34506bd09ae1a5826a8497089c125424f844e093a126c22704990fd61b683f48a7f149c29f439b86d60e6a1d0c36b07410b361a482cc848708941214241844a090211fc225047d09b61a5826c87e30db41f84231844608c214bc229052d0a4e114829286b30d141ac4357868a0d5a1bfc36906fd0df61b4837c87070da41c1445186de11421cec36b07390e7e1b5839e87470dac1d1444d86de113222ac36f08a9113e1b7844e89eb14a427a44338a5a10ca3f2c8530fc921464298850906f214c41b482390a6208a3f1c8530fc51f3642987cc83d322fc0f447ef917e1fba43cc8bf10f1220e45f888290d722fc45847cb917e1f2a422c8bf10d51f8645f87e0802321140084807908a201a3e0c8450f811ed642287b49057211441547a191661e82455c8b311551efe45987be911b22cc446408b91da022a475c8ed11d522064768880903f23b440f48959206225244ec903113923964898910915f244c45748939226224a43bc91310ed20ee489883a9187247446147a5923a1e92456c91d1159226648e889890f7247443d4839923a20e2416c91d10590636472818c91c7239447b48a991ca22a2421c8e510851bce47e86f290df23f4437484191fa21023dec8fd0f791876485861c914f242c45347f992121fe23cac9090f29221e48488868e9f248c3a748cd924e1d3a465c91f0e9d2326492874e918b24843a748c392361d3a379c90d0de51876471861c8aaf23242ab47fb918a155a3fcc8c30aad1fde46685568feb232c2ab41e98ff207a23f9c7f703d11f963fd81e88f6f1fd40f447a58fe607a20c6c7e50319022e3db808a80231e9400847a18f4200423cec79d00211e663cc80108f2b1e540084237844615fc11b52c98096218217dc34705f50bf61a382fc89e714a427944878a56121a245c52b091512262958488891b14ac24644318a5a10c221ac52d08690fbe1b683ee87e70db41f943ed86da0fb2229c36f08a514e629385388a77149c29d505d84564172468c37111a14b1e10a853ca0a70d3c82945498a5e15228ebc37123ad4a661159298a5170d3c945529786ee4a5a962c21324c148663bf9218a4db171c936523f86ea48fa232c66d08c948861ba9220a3b30da48ec52c38b0647b290bc347242d48be1ba922ea4170dac905456f809215ba8e2c371238946e61a791b884eb0d4c13a44458a6a111212bc22b04ad096e115825a84b308ac12c517f86ea45fa1c8c37107210e361b8838c880f0dd4203440186ea10021ffc37507fd1a76116869c887f14d421f443d8a6a10f2221c53508850b561a882d488bb0ddc22e4315869e0c52187c34f061d0c361a7830c84bb08ac12e518984564622152c22d05490aa611682a888bf0ddc22f43bb86e60eea253c533094d129629984a4894714cc25142ad845a0ab2153c22d054d0aae11682aa84bf08ac12f43bd86e60ef21dcc37307710ed61b983b4876f0dcc1db440386ea100a202c3750809118e1bb8462893f14cc24f44a18a661282282c5310a09460e1ba9182a5230ddc9485279845649e28e8c53323a148461169210a583012c8ce52bf884a182295ec1cf02954aee0ba92b991721f7648187dca56f010c1c052b5906a228645f88a09063240c41852b38326074a958c67f07024abe42e88f8a237)) (q (ReplayFast.packedGroup 6 0xd3c1a985cf298954064038234a9ff0f441bf51f7a3ee17b2a7ec3cb299d53ee2f688e1a9362382a7cc071250216d2991d323046953de1f08392a4bb160c92e546985da51a2a1fc7670eb250faa7acd9329823662a79c5990b6953c63309286a9df011401c8d6ca9db072c06754eb8ad2097aa74c0390702491c03854e78ac21822710c7b3299d371e710857d0af6371a710ce210b123752a72c8310f6d538e1e89276a9c3220444f54df82321e52a6ec5590ac21812a6dc15b27e246fe8df8174a9b3173491754d78b161cd434994d58ad21822a69c58b0e6a1a4aa68c4f708b9446e23c911aa99f015c03946958ad21a52a66c013003e0532a65d3730465532633a94c78bc21fe2a62c09104bd530e03f80b0a70700e41e5880510ba23f4208840b0b320f2c02b87fd100a1ffc3cb87b30f3622fc03980710b6a082c06c8635270553061a78353297f176404e825ea97b228446454bb806e08d23fdc7fb0b6d52e69aa85b4a96f17143fc54b5a50e52ce00b8860a79b20b49e654b1821e52b47ed8920a95b15e4a5653578afa4d5c11a54af8a5a038c0f4544d821e5132a56c651290d52ae0b88a92a953161c73654a78ffa20143ca87d5014a0502a52c88d1009528e3d08804a9431734910549f8b1a2182a4ec7a30705526e4038232a9334ddc0d95497810220143df80b4a92b16641cd549389ee4882a48c0890b8e0fcaa47c0810169523618c831f1959522e0e8834f069a522639c833ea90f1b1c23b867ea8e7068ca3954858b1e475aa41c31d16dd520641a87e102e951fe401947d91c619eaa3dc339158d51e63308692a8ef0d3c1a89475825619b415654738e120cfaa38c04910c151be46e85eaa8db08bca35d457016151a60018005049e209c14b546790462332a32c34f06a6513aa31c34f06a64cf2a30c13f1fb619faa2fc7c10169517603f80b4a8b70bb4a2cc5c52245515e3de8800a8ab1b7417454538e6a1a5aa28c6610e6a1a6aa27c09104ad513609f91c90469512e36082e8a8931634212838ca88f0f2c2cc8057074151160209443827e51068e48232a87f1924a1ec353069a0a1aa1dc48f251950e632d811908a150de090814ca86b08cca19c67f11c6200aa18c6510cfd50be39b833ca85b4ad4246542b8cc24a5aa14c6150c7d502625e9408a84f20b442353118efa0844988445b88b6129a9adc66b26b51c76375871ca84b010411754238b1e47129aec0e326b95086352815b09194ede10980d9276e1502a0fc3cd24ed5076039941ba40a08ca8d9c1ff22a646caa0cc39707b94d9e107806b26cd505e07280e7005d5056978835e85f7060c37582faa8271aec16a5411843a46eaa07c851243150361099374a817084c2a0540982b61a942455407906220f2a02c8070fed500e1448671058150062c4838092330c7448c53ffa2a600ba41bc83711814ff6309863ea49b49345ee52ed841206149768540a7f7056435382cca4eb12f42648d3c9a07340c55c8a9109722ac2681d2751a06354a9fccbdf1746134452553f3a7ce2ab425f8a9295672acc9f953f782d207fa559c4cd15654fd60b484a6a653083c99452b18dd24ac29f9d3f31a0a133c54753f3896a12dc5494ab3899612cc55953f18d4a1b2a9f7c15902b62d920c7c18f03a5454e094812503fd3e0e8a98f83081a44929f6c5e717cd4fae52885e714994fa626684c31a014f9e26584c115194f960c9832d03a54f8e1a7819303fd4f860c98312a7bf01ac9b653dd89864aa29c7c25b0c4e4e3a9edc62f01e6110a9d7c15f275d4f66025814ca7af02449ea539ba7360dfa9eac5cf04b54da61989368a5df085497753078de24c1a9e9c19325154f463318698a79f0844931877d24724f36423835ea79707d482e8312a79308143b780a926e1239e46188e6a44f08143e587ef244d4f1e0548205278b4d049e1d18f01fd4f060af86ab03d220d4165536ba6d603fa8e6c527096e056c8e653bf80aa090a9dec06b02f14eee374871ca77305e43f08834a6174c2c0dc53b788664ed644088baa54f083c95353b3823e0a929d8c16909494a9e2618541254e1c6a958c77125614ebe35582ca8fb71f6c0d753ad8fca22129d5c15f0d5649ba48cc1830dd624640da53a98fba1eda3fac0550b361fd29d3c047018d4e9617e84f510d620fa9d1c18509e51fee3cd87faa743061c17d539f849e01549cec7a110314e6e2db93998f36215a9cbc09d04b54e5602488d0a72743fc7da847921ad4e463ee884b06bd4e3e2ec8810a71b067c188538b826e3c729c4c55b0ad21a629c3c2850c0d4e1644e88b8a7074d1c21953819fae45ac23c8471222e4574024856f071e4dfe26c845ca6fb1d74324537b826e06c29bcc35d036a4dde3f7884ea6eb036407f5373a6460e029b8c5e726994dbe33386bea47702fc91d533f83064cfa0c8c18f032200ba99fc31d267d4db60ac8178a6d746343f9487d915e21f2473c8e70c7d4da60c9927aa6cf150495c817aa6cb163c34c47a983161bc43d453638be21f063e088e0a6c31ad43b4535f87ce4d7630d8432a6b7199c3b453598c3609aa9abc5b726ab1e6c3ff53538ca21fe29a8c795269f1ff4119534d81ae1854935534b83060c640da5349863e0d6a9a3d2d301fd4d1606b80fea6871d7c13a53418ee214fa99fc6eb05f94cf62e78258a677) (q (ReplayFast.packedGroup 6 0x1a041248203195a2ff26d7c7a5108d2fee6ef834f06a20d4c6078c1917f62fca6d1c47508f2368c6d48d65857a1b749324919869e0d3448c8d651b6211e46af8e049acb24646b28daf1b7e11e4a458e6c9b5f377c2cd8daf1b6a522c6e04db58b1201141b48ddf044a194423682331b7a1ff43fc85bd0b8e54bc6da4df386a20d346f54daf88f207446d74deb857a51526d7c34f069a0cec15e8e5e9b4f081c9bc4d67840e1df49bc4d65a8ca0d3c1a68daf08f237e46afc1d129112466a3289191bd935661a7834d100a200c3ea88e3028251cc34049199bfe31bc2c4804506d2377c1128db7021e35642cd944d04661ff44028803104a1f5447181410406397c32886810cfe1fe414b876d0b8a24626accc6f1b6e0c5c6558e6c995b0a5c17b81b526ee0d6a655c589008a377c1198651021e1ff44028803104a1f5442e88e3052a0a5c429813f07021a0433f82c705ee080c268876d036a1b3c48087ea97f7091c5fd4c6f857a2d2a5fdc589008a0da4112823926a12b7e1a88b6294eb51040a043e982320fa24afc589008a08ca1f4c65b08a5022e0458e0885231cd40c6c58b0d35022e6e5892503e207dc0458d971b2a36340e980450b12043c11987fd100a200c40087ff100e20943ea885d11ba1e6c1f482c114ea0a5c2a9864b031a369ca6986c10dba368ca0f8da4831b209408782970c961554148881306d235646ef8225069e0d4c0c68d9329ea102c4af838306fe17b438484751b461b74349855b04be369403c85b10f2a08e45fd4a75821e0da41a88353069a0bb46c994f515be050423784751b42368c33086dd29a6369c4af831b15ba29d45774adf85da53d46c9810f06d20d441a9834d063a0c644af8da70e6a32046018a75851608ea4afc40b0b8617c211dcddf044a0d3c1a9823a87d3043c1b48adf07d229d4176895f1b2529d61a78c19026e295a4afcddf044a0d3c1a9834d05160c645f5823b847608e43fb87950b7a01e412f43e986a20d34573885308ea36a4a2a8da28117372c492808b07d224946fd834f28ca54d46f443e99b6601046fd8d5f058232b44af8e230b0608cc3fe88051006200440988250faa2374655818d9086043c6ef834305da17141f482970522092c12787150e1e1954162826504c6021c4648c6f03d2080c0c6495f821e01046ef8225069e0d441a995031bd20bb453a895f16b22cbc707823901124e749364cad9b661c2465687351c4532b60208d5f0b0608cc3fe88031002204c412884311ba0fa4655d4651bd1329e0b8807287d3043c6ef834305da1714125824f052e0c8c19282910bd6099413180870caa19643be81ab058a49ba045cdeb058237fc338808b07d236da5fcc00d052d29d62c5842306431734304418d85da210c190820d0ee60d7c427884703d2230c08a80870dd206321f4c0450b1208cc3ff879b1006210c40287d50ffa209440986711bbe0d3c1a1810f08de11d4a8382ed052249b414b82c5058e15542a9864b0496093c131808707d20b9453a8bf90e2a31bc09b8321041a0d7c425884f0fba24040f481790d9635941e885b698df0d3c1a68139063e29c25fcc325026e29da53ac709064a04dc0d58d6114e90fa65fc82e507d21a4a5fcc55b0b1638fca978e6487d31c241928137035629d439a8d66811716240228df31bea08cc08783691bbe08941a1835106a60d343fe88050faa21740a0813f07020e0c0d581a717f20c6463b8bfd058a0a2c11d82390ff21e542de83e901b653140458d5b0fe52fe64128ddf044a0d3c1a1835106a60d346378bf9192e0a5c16282c704720c7c32d86590f2a32b406d82e5195613443bc86cb239e2414654886b09e614246534df5821e16240228ddf069e0d441a682ed046631bc64b8805058e1f5442e8141027e0e0417281ab19561344a944df3869e51946d782ed16ed37ae5a58dff2a6e54e4237847908ea37cc2c48045069e0d346f58df50b86102c119880111ba17c45a08df786362d0a6f9d5031bf237cc2c594509beb39bc7328e691bee198436e953d298937ae6f594c1298a390c71c855b0ad21b7434c4deb9bf237cc6fa8deb0cc254bc36e953d8ab61a62a9dc6dd0d2d54e6a328daeaa6f0d3ca9ac2ed168154ce4288906aa630ba436085b6aa5f1084a49552d852e20ac3fb552b858e54a63bc95278d96241ca92c85106bd29d66ef834f06860d3416281e9109e29c453a95238ef20d7a5c1c31f1705548627b80c908c5547e023951d82420522a8dc55b181715a43494adf869e0d441a68c0b181a0c6456f55198f4e217aa8bc31d192d24964928dcaaa2b465c12049259b8e2492a89c017004a032aa85c01d0195032600b80250191541600b8025019d249670a950b2a0a0114a3b8db72a2611e472382330ffa221c08889250c9e14ac22855139cbe0d3c1a8866305660a9a492c2330c9e11c4088836f1bbe08941a187fd100a200c44387d511c6114422991d5027e19fc34084bd0d4a056c374818504061db43678925120a015443581e90f2a021427a51e188e2193c8f0550b869e0d44a855511a93623eaa6ac55d29a953161a783532989543e723846d1cbd543602a8072aa0b0d3c1a895052a170ac49d9550984161dd49a655059b6e541470a5507a8ca37b2a82c045046a51dc723880510ba0da423789111af5528621194a0aa07) (ReplayFast.packedGroup 6 0x98412085530b3e11548a284830775206600a825a814b02947ea411786de045c03e879486cf13ac1cd87890ed1029674985751e3a02947eb8fd90ab615d42ac8f8f06ce3f223e7c51b0a4a155e0ca850486cf101420182330ffa1e5c217879d09da221c327836708aa120c1dd8fc686cf08cc3fe8797085e1e74234864f001a0d9c7e3439b89d61ac42714367846620143df85311006238c1dd8439086e36dc7e984ff09fa125c24a81ff0ed215141cd80f706ce155c29281c91f6613ac38b86c10cf5155e2a2851104410e6e05681a30a4a1e0427540a59fae3e3c20785c3010208cc3fe8805100246ac3df88dd07e602d490185f080cf00c400b801500260e6c03380a50aae3c723d3c59b00aa09022abcfd70ab615d42ac8f8f1fb208cc40088dd0ffa088c1b7864f0aae3f242e1840f0ff217b42d48cf28aaf193c11987fd110e1e5c202840309da10bc229844d0012120c1dd88bf1f8d0b3604085c31be502962ae855b0aea3a6c7438e9d1ce2193c96187fd100a200c40988870f7e238c340891f0e123a340528e8b07d213b420285231d22068c040840f0169029615782ab05d60bfca2c8e8880cf156c2ba85590062005c00a80131bea019c751864f02220dbc11180a51d060b342288453090613b41dd84051cf239ec2cc85c30aae238c3e98dbe859b540444740a59dfe193c0888dfb2585019e32781110aba15d42ac87a700ce37a432781110ab615d42ac836f200608a416687d5111a475447983cb00ae33cc05287a08f3b16641e58057073d0b3647c864f290e19fc36082cd0f9e221c70242cd91f2193c33f86c30d8240d4340870b290e23ec088836f23aa04fc0d2816d1b6a222c801882904520a5414b82eb101e0b342cd80550482155c13085c504be3fea166c819059a20bc419883b103e0bf42e2807f0aae09343ce859501be09b247dd1e1035a23e43ea91d491e7114424183bb2041019e2ac8575190a193c088836f1c1e23cc47c88fb110e1f5422891d5027e120c0d68b9d07760f2c033897d2015383e2ac8575190a193c088855b06de521c33f86c11c0a223c3eb91d5027e06b45ce8067201a25f61578c4112fa02940084e058c9e04446dac45108a6120c27683bb080a139c81e902b2046103c1e58cf2990b04446da47a78c9e04446428de90f4d37ee3fe88051006221c3ea88e308a6475490186808f4f3cdc3d3864f0222223c47d845123c2120c79583bb055e3cbc1e58c328f4f3cdc32781110fae1e9c49091d51e66068c6fd82a9055a0abc79591e111e6221c2288453090613b427185230a861bec39e4dfb85863ca46e0c59b277d32163278111190a04fc3e787d10fa6221c3d7880308a208d424183bb29fa3cba642c64f02e232147998f4f1b7a08cc6e083e8990b05bc0b6864f022232141e58dfb08a2120c1dd8f689bf7223c40382351e613216327811118660b0417282e105b20c5c2738d011972321424186c50d860d74228884b109e223c41887ef0fae20ac16591d526960a5a6facdf51ef537e62cc83cb0b6d37d67808575206e04440188db586de088c6da82329be7103c1f848bf879622fa6dac8050faa04fc6da8067173936d6a538bac8737156c2ac8031002a004c7ea839b22d204442ba80310c9e36d481d8de9844636f445984531b83201440184ed0faa238c6dfd1d50d02068c8ff4db58aea36d26ded49b111d36d68198db38c9e044411188b30ffa200c44388e3090b114433f84830d82139a222c5c50466495c891439b87360eec2418db3088a3c3c242917c9b673e24740848582e21212222c1111b6605c42224db3822212148208993a4ce4b0a242c1110c9e114444787d7027d0e6e1cd9025228a3ba40b8890887370444242839b079211167888ea70c9e088c22894a511650e6e24284a9088e264c6798cfb151a05c47878f111d4e3a04207839b100a22ca1cdc485093e12843af81fb0736100c5468fcd02e23bca1cdc88d10ce10bc222839d07361014004855309da11526d8c41106fd368e3ad87531b2f1a4439e4d73813602741894d678d7a4fd26afc3e30769356604085c3081e46841f8484184660c944208800995b00f401b8e769957046414b828b046531be15c93d09833202c3ff4bf389ee4a5a492c77f0a7d24663bc835d2a661b2a123c34f069a0af4a17408b9b96249404589191bf636cc020810f17e6091c60c87fd1b8e08ca60ccddf232e209414a8553048601546b94adf8b0e19441198295051720943fe42479b960a2c70e8d97048e07441a98abf026e28d2123c9251bf6377c6cb94651bd2043c6e58041062e08941a7834d047237cc71385870ca208cc3fe880103a2209446e833f052e1c2439d82f7048e092471187950bd625246b38962851724946fd810f069e2b7c63786510516389c15e8c1897e7365c4928dfb1b66043c6568bf318df32ac6378e26995701042c38caa97e736cc1a7834d08ee2fca656c34f069a19445f9cd5f1c4d24660458dcb124a24646c68da317e52fee15e869697e724946ca8bfb1b26043c2c4804506d20d3c1a88353195a36a415e8c0f18322fcc14582330ffa201c11d4cad924a36540878589008a1944655cd5904652fee0878589008a0da418b8ddf044a0d4c1a68da317f60af46d486511956166ca2682330ffa201440188250ff21f5447182970282)))) (q (q (ReplayFast.packedGroup 6 0x36b46b78c59096e31526b7d2531b86166c6b783d30b1e3644254854b0b2600dc11988050faa1ecc03991ef001204fc6dd804b29ed04fe020813e9b5b36442cd854b057e370c6d680410222510c0b88d6ea4a753146c8854b24a6370a93bc2bf23ff07340a54d918b3647fc6f38e691b22378423394c4a3ff166c234847723fe37826c8c59b1cd2378423580e1290a3642929c045079a532a8ffce6d1b7547be2998535076a494c1df804f00e5472e15891caa34b465c3d64e6f8562047c733c04702993976048825a9c8b1b7494a4e438f6a21a2720c03700aa507271bce371cde299a71bc4b5099e298a71ac58b0d3138a602483929c3316648f74e03844e15dca5b4df18232196ca964dd7804a00540a440e181c2373a6bad39924ed14c601991a481c335d40708e5c87d7015449340e19be20fac7018e570a6210440708e188a63171401e857d0a5e14c46eb880510021efc46e945d0be2068c38485209c0737c420485c500fe00f472b857d1c0608ca6f8c3eb264a37c2712c275050d375e01e8e249aeb0fac721841b081200f472b857d1bae217c6ba4dd7807a540472b4d8982320a5a1f5cdbb07d6362472b85771bae38d404085c3081e380c7148dce9c0714bc298880510021efc7014e299cae36246eb8e258aee08ca70fc3d111f9386e0e782bb0295380e46e80b50be237960d192909baf00f46e74d899bae00cc6c44dd79cae375c42f88071c35375e6c48e411c06395c70f8dd71bca02041b682230afa1e54084814d0096389420694fe9c3f1ff470dc2351bad380e040836d1cda399c72b82b11bae380c111803d293a04643fe87951b12379602a8de49c23166c2da4dfd839e1cec6edc36105760d021f5cdbb07d6373a6bcc5cf04b935d66bc8e1887d74e747368e570a5e14c42be803d07d61cd428d851f0812068c6ba885f1af2384404080b528ae52726bcc37f07a235fa6bac03d2a010fae01e8e570afa4e741f587a31af10fae01e8e5704460fac9ce8e111c3637f41b68081023252743fe87951bb601546ba4d799c3e35e471b846d1c8935e672b87570a5e14cc3b0840d1af20dfc37083bf09c5387e9ac8e349b87166c6e143eb9b9e0a449ce83ea8523198c15c829087d70fac72b4d79881a38a41bf94a71c3d0fae2be803d0466201442e91ff05620fac6bc4e29881a0f341bf4d799c6e38446bc8e4506de11b448843eb8afa00f411988050f7e1ff411191ff0a6214d41b6942f1c52386ca62864f0ff22d3c1f58b48a85f0204206942f016939ae10a8e638efe38ee1af921b258d387e70f8e3b1cd6398c23693589b5b166c6d654fd8a5e14cc27154bda97a50229d6d3ad0865539e4418432a64303641099321020153162cd8ddaa983047c15554a78a5e14cc1df84e8a94b173c30152d7a5ae18faa4ec57d23d9526e176926ca917198c08f82b90555521e48088c4a89b521c2978533289a34faa43c52f0a6649d2a39c05b0b3e0e7aa28c64f1fb64752a26c4b71a8d510695086cea4eb133c93a405980b21e52a17c1a30295507e3cf885aa7eb1564a73539d884a4de62c692c8a6b310341c1533786c20cfa992c5310a6a4bf604e85d9080d4b9e33182aa81c3106407052918e12147a932c01d018d0386298853508020ffc00a855b10c1037606e80e10f2947fe299853108c947f600e8406a3b70114a4e51cb823e05328d0c13f1fb73f6c340515781c64d62815c2091dd214fa811c4d52017229c42b4fcd8efa184c1088e8b9d160d7a794c77b258a3ba696b86409d1b1df41ac4e8ba5ce2132744d3350e3539eea0d80769cdf12f46304e6d8a6614c47324e698cc24a42732c12108bd11961bb84649c8714c429a8e3f8b9a0ffa71cc0a9040a1dbc18f932526f1389e352815b0ef20d7c42587dd113a24040bc848d07961b3a711c705033e0c4a70ec31f063a29c2707c7730dd24cda702c5270cee205c95086ca9bf70cbc9454df58f0647f26f9d3990b6937a68a992869b7f07ac97e488d8af2521a228c7d5111a04fc25e84509b6b016c120481990323c026d9c56904b933ce3df91da91f3472c96148199032109447c8819070e00c46798ea90b0e36cc40182329b6711c4327811111c61f4c445867f027e114436084bd0906139c7854cf391f211c4327811110320e1c018857f1d4636cc96189930ffa200c44388e308a219fc25e8efa9033012c40c8e92990b1e24370897d8ebe192247cc04b1d25206678088191d4523ce2e78608903300c440c48bf8b9e181240cc8b10b0e11c432781111bf50e2e2e684028713176420240a58092012c01880150026163c2c6838b0712019c05284711e02004c00a8031014a20642388f7a905f0b9427548198026005401880a508e240dc009801500620294238916b0026005401880a508d611c440c8223022215d42ac836f04661ff43ff87970f3620bc45f85990796015c6fc83a10f2a1b04241808109ce455245fc03104661ff48d58013229e0b3489c842f077120be018857504661ff43cb855b002a100c217879d0ab60054201840508e211ac00985590a62397c8b2913909fe13f41dd8439086e125c24a81ff0ed2151436f84ea9033156c2ac917d20823e2440c8f109053020420780b09033004c96187fd110e465c1118111006200541b7908100aa1e5403f8081214e455c20284ed1032) (q (ReplayFast.packedGroup 6 0x96a43ed31f10fa4d22af8cb9916e22e6c98f8ba0abdf083c0ac95dcabdb19dc53047f18dd2061438d87f1036557ae0888a74abd30c7c56a55e7912a120220bc37b082d4a9e1078e050cee1d1c95341b7826e06da8dfd1bf0d95579626795e38eee1502af0c0a91591577e26c8548abbb4aec29d55dba1360f4484455d98ff21eb2aebc15f091557562658638ab9f1d543af95cea4af2b0409b8b4aa46748cc92b4e4380ae511c72180708c7316c431c55d39cfa3ddc1e88f5ea6531dec99455d18892122aae7c4df0dc1573618f92a8ab97058c2315503aa064462994c1592651572614c8dfb03e60b52ae3c1592a7d1e663d78798aacf04dcab355c58d4a1232ae1c77b0a8157060ac81748a731dec29c47db84061f6c0ba510783c610d2773d1071dcd56fe751901507a240caadec59926ad56ee8d3816aab7333ac31c8c7aab6f16c463f55b5899a133c65f4b658d4e2d92ad9c4c3099e2f3273dc0371cf556c61d28630a7534ea40ba55af824e07faad6c0e9011e024c29a9581087d56ae38588c28747167c1d155a9833e065c23155a788c6128aad2c03729760f2c02b9206aa2b54543fe4845908a23baad1c037007a3a0aad0ceff22ce0f2c89b559f88da425aacec4cd2815566e7879129078a450a3d1c0450f4551bea3788009b6b167c6da559983da12920a8c4d102a1565e8d287a6ab2b22bc4245593a2a6118a3d1c7a31305075601e8cf3298506e601e8cf3000506de0db81d50371365e020823282f71d743aa8d9682ef05ec0eb8176ab2307740d9558f906254faac6c10f1241562e23c91daa8830cb406752b1884e0e3a6a5c20f25612aee3bb944095572aac55d8d4b0986355aac4ca8719d6130c66c5587833e0c528e0c6a723824f7aac2c0552ac1509e2cd87a7101320242da4d4589be0ba255bc779041a509a555cd45156e13045554d45899e13246a255838d4e3812773cf091dce3b72ac0c05f092e0eea9f9d35f27e5378e2678de2aaff1a9c0ac926eaafb1ddc107957b899e1502932c01324c955e620588fca337466c1204867901e219c9055577881e10ca980c4bd260106f604781bd019d509e9fd942706b918e63ba8638aaeb00d47505573860a097294dc20d253555c65ab85e7168d55be95d8540aadb179c5cb529b899e4a6aab5c1d1019944261e583d1221155a69408070aacf060c7e25565804a031a985c2032615510626594410a81558e3df8828816f1b7427540b38d4e1b3a001c0b7000602caab0c03900e2491e92388fcaabf064c1885487a90e1b3a31cc6a70c721b3c7a9c90111d13d467a9840b1ea155762068f5aaab70244065555997722dcc18d8b86aaaf0c4c9f0819b019d555602a87a72aa746940385551842e074aaa7c651021e0a5a6f9cdf306fd553600680b4aa8b043c83b54db91fe1b2aa65c09904b501b601b806c9be30dbc6f8545188e25142655c65b195523e601e88f8932700f44c94de99cd237a2a57c4bd29b54f0629593c0a39b083c8e651d38b02474a713c4b91c4d38163b68e0491f715fc47d53838b024e0a9b3c4cd26cd4a9e3b892a6a7bf082c9ef531384224c4aa0dc4732a894a96a65941a95734a9455c542f842650ba8edc58923b54d6601f93589beb0d3c6fa547b866a51ea9f4c34b295d4d7e26793e8a693038c9af531f83164c7a9a2c21126894bae10992ea902f149c40b49838b12260a656c0451959116e35a845a85f70c7417d4991840e4d22489c369122524461b4891091ef089c47b48b3844622ca4c1c04506fd25462cc859b20cd252e4c8894b13060c644a8494b86360c7c4a549919302264418e894caa9708b41158fef867a0d040c983149f173fe47c584791fdd387e2bd8e1ea5cb012420e92e4aa9301fc2e2824caa8f0f3c23a8380aa8b16141e78380aa8713dc20243f987f203b421f53b18d7a4ec2aa0c66305661a62702c4c11c0954fe35382caa76b14fc9da8434aa7b1d7c3ae866f254554e62878462aa6f16841dc553580ba07faa83c21701ce07fa76bced72a0e532c1e59114aa0f506c76c4ed7aa0e506c76b5507a9964412a81d139078645a2a7fceb91cfa3bfc92c8ea2a9ef166c12054cb87a20f1489a541b9dfa0f0c772406da83601b2a62d35b055514d629a80e903fd52de1068174935b081c108820d1359461e5708c25026e29626a9c31915d52ae68c38ab9230e12c46a954a78bb2027428c944d8a221012a21c6270ae550be06b93c3258924763bf891ca73303643098434a697198c3495325813613fc20252ed81220972948c7810dc1495e10481b4a4a7081c9a551ef88be1574a5950778ca20a52736c58f28e129d60208a749c8b072c8de47378b16173c39b4de7913223fa6f1c77725d9377611188b324ae23da6e1c3dd09c536b643388049b2352e411947378e6e180a6b7c4710cfd16ae2cc859b0b2635bc6f185ab298a3774299853507ae0ed22d5c59b1b2216ac23c846f1b5a379a2d5c59b1ade378c2d58de70dba4a546f145ab9b22010c2d58dc29bc3010c1c08855104a043c14a93fb20ed16ae2a585aa9b23166c6b78de30a9636ec6e18e6d1c8a01146f08de708da16aea65854b0aa616aca1a4d6fa3de166c6b78de70d8e12a43b087570dc2364455651ef8ec212a43ab8d6f0dc23644a264d6f8b3635bc6d6ce691bc135be6c8852f0a66) (ReplayFast.packedGroup 6 0x22f43f7854114e64ab45164af985ca0b643bc82812b5e0d7c1428af9109e22f442589010ef2150457b4cb187ba5a5c1f144878d4a121a638c7790a822c8c9298c71193a58246584b238ef22bd458b9609164d2be69fc84cf27cd2bde3bc8b67174658245ee4a31964a0b0231dc28504f217243ae8755043a144c302855d195e0b9434880e92822145c254873b0a12492404f8e5d244259c431d843f05820b6426c839705122c94189817d15ee28c45f1877d06be212c42788310fde2be40d88a4f026e2f3257ccaf9275e2c8a57bcaf703ae08341038a1d14521a9ca16953e95ef1de41af884b109e20c43f78a2f03622bdc52393af14712bde09b95c716c528be4188a2f143a28a40af953e945f20c444e95c728422bca31dc4a904f20a142e48605195e03a417285590bba1d9c306809f244259c421f82c105b25604144853502fa18ec5174af18efa18fa517ca3117c61df41af884f109a21e447596c48c775b0c3bc835f109a23ac42787ef109620c4517863b0b622bc40d88a3f026e2e72578ca232b8e2bc2517cbcb145e4dec5264a2f945e571c57b56c58c7e2f2c5da841717495b0e1068207144628bc31c8a1cad830dcc1b883daab5f5a2c1068207145932d637493a299671d740cb95af06292c96ad782ac946308341038a30963b0ab41604aff90d61fbc6598b1d15fe2c6c98f8b249967307c0da4b299652494c6594b2b96560c6c18f8afe96572cac18c8cb4ab631684ad856bf8aae146a8aacf85081e4552a73d4e7109d5af6aff8ee6aa6754cc36656bb89a24f7a0bbc4d102ed5ae602d824282ef01ac0bb56b78bce1c72832d0650ae55a863bc96a09813036406b8c08ad6b54cc9f849c1841a080c4e056b3ab5e00bab58c12b08c55666acc91ba8747016c1d156af81e2182c1d9c3b300c15ab610d91baa6bf4fcc9af84d1099233fab55d11322c6102c8a456a9875201827b5cf6b07963e026c4c6511b115a9e9aa8230ad4b0f0ca7956a3830648cab50c76d19d956be3b38765024656bab4fc5670ada18c2b4ec77906b915961b98564ad37123c1ee56998b420ef2b4bc3a509c93f0e2068fc2ad2b198c154456586ea1594b49c0e9087d15ae2b58c2c99d31ddc3bc8ce8ad23295453f8a7b14e22a044c5c34b13155a3e0738060ad1b015c4934ab39d4a3bc47858edd0b062aca899cefb22660f2c8b04c938d4a1a9c649568b842a08241078a20a1af435c1e683d31d91435e86c83cf1da12a4e87e90d707a23b3a547c4c9097a33ea546ca8d151e12bc54956899df6444c1e89160a7634ec44c756878b420ed2b42c16500c132be2ac8caead0704dc66b4de3834214d2681cfc91fae102c7dd4ab388161e8a4c7cab31a05262e3529638931324e44c5894d131e378c4c44b0d9506080c58655b98b0639ea9ffcce9197616c4adc4caf8ab618c260fc185030632ba576c5812ac10dde3b387650ebe0184253837727fd15ae5768319183d15962b2856aad031744201471f840e1c7ab3fc6a72c715976047808d03fd479e3b387652cba57cc8f3567d80ba0ee2883c6a50732441c246567b8ba6096ab3cc09903fd2a9625a8aa4acef1744917567580260074067535fa6be351c2638d08ace70f4473f5671808e59be0678025029159b626784c919a959ae14e9586acd3056463b557b8eda55eab1ed63d0fb1599e2649630accb00741dc55dd89865772b0dc4492c35598e0a982d4acc306140f451cf830a473ab2fcf530d9959762e98258a72f174c9cb565b9142213ab2cc3e72299595e3b68203099204dc33b962eacab080c98c56538d1259463ae875508561cf2b26c32d2c99593e94f81dd2555593614e955eac971a2433752ab826e4aaa40bd53f106a22f440b4d5f845a0b521eccd5f07b112fe26184bf147d59264b389650ae5591e441884eac8b21ec98e564380420ee2b20c4570cdd58fe711851c86b7081c18f835b2a66583ab1ec1850f4958ee2b185690c6158e6296931f0de25862ac8c2032b220d72b1bcb4907ce2d3ab1acb89170e0f9c5c7563397762eb41f38bc6ac6304dc106831f06b65646425884f0fba1fbcac8562f82b21a9c8df562d83da128a9c6c29d271958ae56083191681532e18794cb0621588e0cd825aab1f563c3db560185c22d4aafcd62305a956ceafc8a4f2b662f7aafcd5f92c022f22b14c159253d589e09b837b1f7515ae2b586309be308a46f8562589be5042b11c1f3062958862e48602ac3f174c72e5591ab2205d2b0ec75d0eaa0ce439e561b8992502423f88931135243e487871aac3322bc46556178ece1d940dd8147282e07fab0ac5c90c09481e01b92072975510e3159442ac270a74188561195ae0c7c5f2560f8eda19dc3654173826e14ec95c8172aabb29142568a46a1d743acaae90da8e3f1dd433b85e7063e1c7cb06d33506b9582eb058ba7149e131c5e6560bac1613442648b9cac1728fc2628a44ac1316c40595607808e052224fc4a3093e059c1dc56058b4e1fe2b01c22d06ee19b42b95601abf256cc5224937926624dc2b9497992ee25e42b952bb837e033a94fc4c3041e04dc95d929eabff57fc25c84ad179957fe5e284c517a957f62668bc8abf7495c51b55f98992130452546d18cc21a62366c6d10e821b32afbc0f503fd48ce919853aabeb0cc439e55cb894a572c24f55f3812a))) (q (ReplayFast.packedGroup 6 0x369ca93817d27ee2d9a581c91d2d992bfe2548af585b22474a938af495f71de4a99835e95bb075c142827902be1d5410e941109b2145c08396750a12121c58b8afe9463330c6668ce319ba335c1f38fca931718345188add15f62c2c581898b16112bfe57f8739164632bcb4c91d707b92c8e3139221087e0f5c2c89443055e31e258bc7670eca2c068a9845e95ff121cb3a875d0eaa1cf40bd8689290a510cb4c83dc95ef5b3c56b44878032009c06741d783ae2a3463a81d7151a0a042438a91970a25fe5d18a911cc5121e0eb8a8d050a09e42438caf09d60e34b44448783ae2a34142828112fe121c3068b95020e2e44100877717262a3e2a085b11dd125fe10b8106890f057c140828503ae2a34243838d02f60c5c9548de312fe2f7a4d4c5b10c8125fe16c8af6890f075c546851d02be0a0413c828509d656bc313875d1dce10dc6df8505090e1a443448739124a0b64a218a9312fe2e02243d5af0c56189c3ae87550e7a164418b832f05b2580c9548de31096213c44e8901135215cc22b8bdf086e2c8c2438a2d1a7a04dc5584a8d843a041a4ccca8d151e34042588d04893f1d7c2d0849f2d0d075e14282790502057c3b38765020a2bfc4cc8caf2d3e47140eb867109d631d458080bf017206fc0ff860b23165a1cb5e8b85162e2a4610a820d15212c5e7318c872a4e3422580c1d7195e4714b0f809f2cea54dc76b8b852a6e3b5cad78c750e7214747118b1717021de471d8ba283af32bc8e2809f0eba1d54b0e873d2cea0c5c19795371dae2c5c5ca8b91160232540eb968b2d452c5e6f1884f0fde4cb458b92531939266657f828118e21a443449423288613ac63a89612d1224744cc497f8ef20d7c425884f120222f42a0897e98e30414142828102be1d743aa961d0e7a0c5c19784eb26f631d46388b9527ce2e12638cc7509d618ac3b395af1bc6212c4278901117a1fbcb3a809f255231c49f983bb087e4b947738ba2a7e747440b484fb0a694dee0af937a83af075c53c81d709962a0a9f3cb930b6245829bdd61d0a39378ead7969d2d8531c69548c7116512bfe13c961f020a0a14140815f0eaa1d7c28b941109ce1424b3a8aff0e721a44344942326be378ca9b8ed7094e07cc93d8b8519372e943be8c9b06be213c43595f09bc7189c4928de295ff145cb3a87550a1250443ae873d062e0cbc6f18caf238a54dc76b8afea6bf1d9c3b2959295ff2e1404f8aff193708341038a2295ff0d5c42787ef15fe1de45648da724a6061464d4de38ece189c31592212b5a10fc0679581002e378a66bca852d062c3a65ec57d03a931fe1ab884b12024aa44d4d3e7135131e63ae875f2c9531d69f993f8960b1df41af4af98b121e8a29ec53d150529f608f8148924b0cbcb118835045a510a41ac32f053a588a29ec4c114f912369af93f31505105e3bd92e082bf14f414282790502172417282d902be249428c860482bf17240af8513082e123425483e12b622ae466c966d14f91236289848d150e33bc63f8b1119d61dec0ac929f19b112362ee860d106a5a2c3bb848d25c22a12246c8350eee5a2c2ee860d09192bbe09b962e94632534a218b04906b144c5c844178bba183441a8417150e56d4675441783ae105a41ac5dd0c1a20d45438cef162233ac3bd820325c120d62ee860d082e183441a820f0eee1236970848c906b18349ff448d98fa2c3cb148cd682bf17242ee860d0c0a16340af96c7172a105c0eb93ff041e1ddcaf288bb11d618fc5c94417950a29e453695d51505075e26784d11975057e2e48605195e03a42c686910aba17743aa860d043a504492484a90e76142404f8e5d244259c421f82c1072e0a24592927b02fa105c26c815f150e31fc66f81590d5612320afc1d714da29fc353815f091b50b49d741d7891a075c1018aef16121a9ca1695c6891b20d45778c7718f24dec352815b091a22743f548358d4e0564ae3883511421f84246817519a204dc5844417882e2a1c5888cc519b2589c65f487984064dea20bc417150a29e431c8a6c882f28c43ba863f11d223bc41888792b8e31d463b841718e528c66618cbd161e589c66b453d8a7a1464142853d0b921814492c3390d2209e41428caf01d2157410b82d9249239740e69369146118eeb668ad48a7b14f457c82810c76249413c82850aca172417296c517022f7ca9f84a907c256c455c8d3f9a7e12dc556553fa5522f7aa10c59b26ad14f629e8af9050218ecad782850bba18341729421109a23ac9f9953ead9f0c645bf56cd86322df229ecaf9050218ecad7828505ca508442788bd0a7a2f7ab65c7791c755b265b395278ef21a9ca9356c787ba0f8cad884e495f32be431d8925050a09e4b634aa5954a2aa2b63d6c7084a0f8ab63c6c10b92109427295b107b95b1630085c9065e588c116829d0ae6168421283dcad5f02ec060918a890f1d743af9443087e19bc1cb8447090d588e829962325152bde425890115ed58263b387650ebe182c1bb81ff0946168409486312d5e00ba9f3c97f133128b63bc95911459269e0f681fb020d25fe3bc89a72c1225fa492c28505ca18ec14085dd0c1a56bc9f389252d8756bca104925909e213445e88eb124a54fe5788d56a8430d7c3be8be2a7cf18ec13c82850b921814657858d05ca32c457cc63b15f129ce18c8a3a945b) (q (ReplayFast.packedGroup 6 0x24e4233847322e924e68bd846d22dd249611696b2893f102417282d90a1a109c2108aef07c631d455989252c76127a492c5a1084e0f8c63a850d013e1d743aa875f0c4e249457a873d2ca628b4338935f004226241dd8b8109462c240a98b931722261c49c894d0eea4a7a57acc75062e0abc4c48b169567458c8998ab315ea444a24fd537093e007c2314989946231fc4c44b178c4e5824a218b1718f12c9e2e192f69647015c02a9068961f010c23c9250836b0b940da4b0d8c9e19ea585c66d2d612c0e21b842c8ecb01fca3643a180823a3a1bbc583046506d60eb815f0a2613ac0da89a704f20a142b284e509060efc20480f70ebe0ddc1c383d7094e1d9407280e92cf65a7ca0b81211e260e823b2c279050a057c0eb80f7020e085ca8e87648f47171403f936301611d962048f130a1a106421f963b08c60094b3d83a18f460e843b28e7d1d4615dc0ea8eb88ecb15dc7218b0316163fc402a8764961707548464b039e5e0fac79e43a196060e8475e8ea716523a02581d025211e2ca47b643a180ae0e823d1c7a31606390c7548ebf197a3a0a581d091204e32f47b747a3a0fe3c3c8a1805b07410ddeb6385d1085906d613c828503ae057c28984eb0aca139414080f7018602ec081810501822c0c272969f0c16587c04f81b506ed1d9603887af0ffe08d481043a180e21eb43d787970ffe0e842a58233206506d63b3876509ca5a7c30581ff02fa28c427583bf095210241cb83ad07ae00bc65987a3062e2c2c3068ac7036a48cc3f38ccb2c8a2ffa585ca311bc64aa442787ef036a2b52584ca3116111e8e3ae87550e7a19c416c8b0b161a2c3c2bb900d0f46434a587ced120aa436402a8aec961b3b4c880901321b600e49918e1e961728c45c08b0917261dd45c885411172240436586a716b52c26b6596c89607075c289810304f20a1431383a5087e1074b634af58b0200e447e8aed10be015c02a880704663fc2579c05700aa419a577c6910b21262e4c58b84933357fc4cc4a31ab5e2c32516c75d0eaa1cf40bd86892885075e17281d693172b2418c8b70891b060c6d341d7850a09e42b2828504f2075c0fa81ef03f603a4081969f091a0ce40e981452c2d12363ae81d703ea09e4072967b12fe0a14140815f131612345c38b930eba1d543068b91172a2c243bb873d0ce256cc643448d83ae09e414280e9195e07d40fd80e501ce040c246898b0eba58ecb408a31145a1474b4c8505296a0f6a516c75f03ae07ec51884a5072e0a044c595af03ea0394074875d04f259ec4bf828501a6183457795b3160628b2577caef0efa2b549da8acc95df2bdc9968b269463262c0eb81f503f6039407380e90206123457a8b0a9317075c0fa81fb01ca039c0748103091a1d7413c967b12fe0a14657963b2d02034c140815f0eaa504426c850915de2e544c58b872c761174657860d24464b2451887752d222e2cb1a81371f91262e587877513152bbe25483450c1a0b64577831715e62ed43be8acb040e2eac5b98bb116be29045db852d03061bc4abf4af395e61df41ac884b109e22744418b23193a081c3f7834516b2060c9568b61178e04dc5244b6190d614a498f81e9148605645b04b5996ee2d645bc8b7b14761a9c0ac95d096472b345699349157d2bce5f183450ef2324c5df8b7f2c722f62577c75d0eaa183439e867115de2ed43be8acb15fe4bd4425890119362eda577caef15e6081c1ab884b109e24044418b230efa326c64ecbc117b64d2459d4c9b8d964fc45b24b2397c61de464986ca95e72b5c3be83591096240456c86cb27e21a9c5794aef97021de4591820714e60c645bb8aef16b12c8e3bc8345159a2b14569967f158525fe1978312891b09e41428caf050254dc591897f091a2e14275913292ff13ac63a838d1dce25fa591d53704f20a14657963b2d020a040af87550ebe5044284838d09ce3b5c25396b11bf62c8c9118cb6964754dc657838d1dae326a56ed2411f05075e56e8af503ad2c26197831716112bd619c832f062e0a0457a8b91161328f4a3d8b8b172a2dbc0c192aa95eb56cc516c281050a378c42795af16464aa456a8a4b179204dc51641d795ba075c0af875d0eaa1cf457a82171612041a64ac20d16092c2610b828504f21d9c3b29485017e02e40df81ff16125a7c30584e507b6017cb4c4b098c4e5b1a57ac75d0eaa057c39e867115ba0a14140851d16122bd464a853dab1259b429e4c95972a2e4c3ba8b870c1a321e5868ac7190e2e445c58a3d0a824b8409b88b90822579a586d68b1619321e5638b9117162dbcab38a3c95eb1d743aa815f0e7a2b7428e8b0905022bd4ad98b2295eb2b74ad98af495ff0c645b94af595ba057c57f82810eaa1d7439e851d161219c4ad78af498e33dd48b1909920622ca62c181d495eb2bd458190f095ff2bfc56e81d716170a0413c82850eaa057c3ae873d0a3a2c242548b23134e2c2a591cb812a7d2c2e3ae87550e7a139425495af0a3a2c24338875f16160de41eb84a7088e2bd458192a91bc6212c44a847b17912c2e2548b0b05b22c0c95496c896172b2cb6385d124452c260cf82b31bf52bfe3ae875502be1cf456e851d0ce2075c14282790502027c082961f290a388c1f195af0952139457f96c31702213c95487ef16512bfe2548aff16061de43b387652552) (ReplayFast.packedGroup 6 0x585e3118810ac1303a4221560380960e4a967c585259d34ae29685291a5557fe00c802b029157f624784f72a8615a422e55f18242143422f4d2f8d8e34baaf3c5cd0ae5579601f83ef10da0dfaaeec6450ed1576e29685290112171c1fa55d58a5a14a429585271a9e0e9469955c58f0a5042adac7890c9156c63c495af8d621b82ac9c01f029110e621c967cab1f201c9614d078a52149c28785151a0d36b66d69494ab13024cab3c0470195557604980caaaa7136492543ef8a5a14a41f752cf88da0e04967844d8a5214ac327844caa8f007c94349038a5214ac236864f12064b3c22644d58a56149c0b8846b09aa54cc44388a487db14b429485c307d95256296852b29290fbe04083eeaa7f4b3ca99c5290a560444227552d88520332832c371070a4192a92c797288d547e3c6924ea96b015c1ce41879026021c12781870f290a5632d8294a947170c1f9547b806601c2a36c7fd2975519e4349435900e52ea939c62324e64f52a16c7170afe17aaa11c0f70c660d54143541b821a042c087958ea82b1a1434594428d670d443598768a38313448e04389813a0e22a05c019004e032a9ffcc3d27ee30ca9fcc58728694fde33b8b548ccb19a43328768a7e7166c40449b5840608144da53e78cbe19743b453d384224ef63bc96b506bd4eb637d8314a72f1ba438c538d828a051c075537b909e22f4a0553738e961b3a8f9c137096205d48f9848aa6c71abc3568572a6bf0d7c0f1884b0fba4b829a1c21127224f7a98ec21126394c8e35284bd0d9d49161d2924503f6110a8e3c829238e0b3298ed41502014c360ad86a50ef20d7c42587dd113a2404a5b940908e21b2a97bc15b097a571297ac4d9074a0f828bac28701e618bc8ba52e184164ef296fd2df16094b6637c86f50eb61374948868b2b960eac91852d78ef6502a955c3a527b5494e04f81d2a4a31dd4a0588b91176240447586c924671d2c32044f18c360d2c294884b109e211c44e93e9118613c42455209804e101203bc685252101d635884a4800301dc0008074a3c3161442986511fb547261da96872367168c3b448e98b1a0e4a25cc4b911d145d68da927904e945ce2d8965f135145be9a182d4a28715641c9514180ba0eda896c21106b926a63ba89a8a1b714b41a5861b28ce09b2474c6130eea16c432088e911de227486d511fa82a03fa883c0410466472409c4afb84222bea86dc883220d302e2c58c0b0c05435e330845ca15f19dc5cb4d019a0244aa84ac5672c8542463098c7092cf184c09e496592ca259c017508f8ab21584301507f876a0eec02e88109bef2d046fb8b56a0ab012c1c750478baa0ffa547c775151d40ee8ab935d2073220c41041438f1646ea09ec77d261a0d62002c143000a04f2815c22300aa409ea51822ea04b1dec8155017a2f20f2c8a04ffd8222043c8574fe988f22c227efc0352a8d3f2e2bf91e091f700ec47d4af58b122bd27cac1cd2a3d3e463bb96a092ff1bec4bf49c184162702674c77519d13e0e37f966a9edf1c149c64f3d8c364c72797c03928353c1e3c596249db71bfcb26445b82c6116a198c33127a53aee1b991b29d4f0da49044e9d8a5a4eb269fc2292a59114608884508ecb00f43b24ab9839a59c2552cab9154a34fc6a34aa5a4ea2a9274aca452bfa2e72731ca45179212dc5e244ab8956130c5234e438ba20ffa57fcb8715fe2b2a1e0c3c1220a0f1c88a43c1879a0f0489a4e3b9eea45242069112997b40c47ba9099197a4582713c9231f7a11d42338fde9bc705e496f83569a0b11c47b04d01a2e611bc7f447a39a021e8c7ca4d0188da11e47c84ce3a2b644c41e58ef899bb081c5bc4cd7843a4922666c1371f65332e3bd92d70a7118fe3bd92d90c7d2de65bc8b0499671df4106952511e13276aae84bb098e2f1264dcb85123a2e8a649c1372b21321e10481372bb931fe20891d298f3123c096463b8c762e42549d0d7152531c65bc92f297ff32bcb0a4bbf841a389a5bfcb8b1cd62f225bcd2e315e12bde57b8b9296e32e2c567831916ed2d861768caa96b30154aa94b298b1a5852593c1ad28a12c5e902822e9613257c2c4804526e52c0e2c2904095eb16042bd903e95df15f42c1858922512ace81a840b205120d641a8e8f1d2a11b474e4835906a11e42378f06906b3b8c2388eda8f4711bc81c46318ca21a022b2c64f0d01127e80b8f8d08e2407a246c05500d90f6e9938ed683af0c6424641b58c4e4884b49417babb63ae20afcecd21e60f4486940d181a2075c28982e52b6503460eb815f036a127c13c828502f603441c2840901ee5b041df870907c22bd42d08ab30f4608ac2e98259106a15ca068c3db01a210b20bdc1d705ca144c63a828504f2127c0af81d7036a102438480f70aca2bbc20c863115ea2acc3d1967b0ba6096400a832f02f60e4a3d1cb0916063ccc3d18ffc960726245814b099cfe1e8c75d498980aa2622581d04703aa3d0257ad17720f640f47858a2d80aa481a318c70922663dd42d0916315661e8c57a822b0ba60964318832f14591e8e0ea87a300663a9257acffd164e4252577c40901ee10b49cb8c709567160c2bb903a81a3168458180d0893f075c06080bb0186057c0da851301ee0a0413c8285020604142b2849e9313160c4934987886e034249cc939224a44b4234911e9273))))) (q (q (q (ReplayFast.packedGroup 6 0x5c96103818503651c6e37487730e355c8e054936a83f307e43b45721ade23d8ab8fc119104f0bb414b882724d95c760c9830c80b3021402c5351844600f40409350a80b088c2c185c3280a08ca8cdc03d23355c6e01b94fb8b0653eab8cc5c3081617b2abcc5812af1491e9238072ad73167cb5c4fe59fca11bc8b843738eb61cf21b8c37306e20f72713c4a91c4d5c5e10980fea787084c9e1853eae2b185431f5713842618fa547c613082d132e2658a8eae230dcc1b88ed6a5bb09ec12d490f8dd24b743b68677115a243ab87c66908b95c3633b970b899258bab84c6a52812379c36557078bce18fab82ca37099a2d12b81c72f0e4a1da2b80d11322ca11e47e956ff9fb211bc8af471d86361c72b7ec21d02855bee2e485cb0ed157deb2e95f6adf345947e991492062377484c46958ab61a52b7bc12b23a15bd63c596acadcf058cb7356f38cc2118a57ac095012e176a577caef15ea40742bb901aa7271a1434585729f6f4e4c7d8d6f31f6211cc7db56f388ea11dc86e4febade63f8c2398feaade711d423c917aade34fb47be846d1f095bbe12d82572ddb175c18856eb8b461ac41de56e989da0fa2b51d6a31eed5b9e35884a2adcb1d4c16a54d988465362b71c08101615a7e021837eabc303a40728402a9c315ec2cd8df2a8db0474b4f445188d611425fcc2ed17f2093a052c38f014a0e328eec78b09b650428d1c2132bc5432e35284bd02b6184c06c843329c2122a6bac3d11aea387a85ec4f7161542ee1d2960880cf104403390aca16757844e750478baa13f42025005813a176412d50018cca118a09dc4fd208d019e033813b1f56102482a413b82760dac033840f08120efc7d590b925924b042ba855d218e430c5f990030b3242fc111864f1d8652eca3687ff0ff21e6c8ee413b8812103c033813b218615dc1df8fab217242d496492c107ae157486390c120061b1c96188030ffe238c3cd85bb0bce468c2348bf3217d04ee82a8faa80cf103c2048067002e0094430855b0276111cb73413b8812019c00b838f077e3b0c8009003218242fc861817108d604ea800c40900ce005c1c781091d860f5c80190c3216a42ccad280a911f1019eb718ec3081204bc20785dd013e42f480284a9200242ec1c6962d071e019c85f50bb881e3b0cb7190050952400401d90baa00b42f476196e5200a0efc80190c102e204ec86150c98b1e1a6a802cec3081204bc2ee809f071a58b41c780672192401486581712dd15b96b71840f2dc95ba61e9813aa17b5b8c761840f2dd2400486090b39d86102401d90b3071a42ee86183d7200642fc85a822329760dbc08880572b4a1ff40518794a167163c8638471217d400694390b3091e4004b3090bca167598485d5001a50e120cb3090b320015ba6b71840f08d642fcb72d661217142ce8599467288d38867108804adc73b0c204840f0ad21574430838d002a5b94b71846b2dcf42e4aa190beadcb103c20490c3200642e486094bb08060f5c3fe842f216a1e5c3ce56e3a1863b0c0b884090aba0e341df9003027715dc01d94bb100a39ec3ea87b3015201cc004813aadc31984b30c4f708c54ff606c8207068a14b45828fcd109e598442688eb109e220c3e5877d04224ff430980d90aee10cc07f85c3014217c48cf94a2a9cb0564a7295c6a69b0814054934cadbf156c2b4869aadbb0efc1c656dba90a074ab6cc427259141dea2d88130ffa4b0a11ec825044a194408787f90f2a08f483b53618a664d82b6bd35b05595b560b486bd05a95186327811128c15b4e8d3814cada30cc418886ff0d3556b610e809308821d543b3862b2b5a5042919c7751096213448088eb24661b3a449c34902b21f922a0c5410902224c45b56cf8ee606146d356cd89be492ab65c1e301fd584e37f9612ad6f1dbcb5b56c988465622b3cc257012a59e2b63c4cd0a813ba630a877b1dd24b5ab62c4f908b95ac6b588f7a989731049fb8c4aad872c2c6b356c188925022b5ec20d27215ad635e84e6852b046414a56b38afa08c2965d2cb20515ac688c841122d55a8e88a841122cd5a862e68404ad3f1d6c18855bbab7607fab49c56d0abe1822581c57b1605515e2089034a7db119c2398f7e9a2b00f4119945701592ad68b19149081e3dd254eca9d095e132455a4a9d9a8212f45574a9ba7da2f8a54cca991536346c2588a9c953712bc2648a9a95332a6468884bd1a295a462ac83baad1708ac13a56838322074ab3fc03b035a02d28fbc58323ee4b0aab1d563100959b6106821113754dee267877726f559ae2e285f0acbf1f04a2e5653844e01fc3ca55118b0e54442b24453822211c43278452a33701fcb29854d0a96466c1265653846654543fe8551102609329aac57d29764d546fc5515aa2a08cab26c21b0a91486e96b921b1609224645688908e83035c9b5473f8e821cfc224848b09e6592e457889aac7b58f40ba462d86a618b43b4419d8bfe19220ccc19d03314c6e27584e5074a4c6a99ac71b266a5a72b22c3d72c594c6e98d8442a4cf5094020810f24cd590e4309222ac73067c3828310ac6b157c2b88692ac5b163c1c655e7837605221bac3750b16579a922c7550ea649120ccc199005d58a610b9248ac4f050c358962ca41348242b95625887a10fc3af931b83f6129a380c19f26351bf637e87010ae5) (q (ReplayFast.packedGroup 6 0xb9449989770ef20d7c42781e902b2056c4ad96d512dd24de49e80ab0a2225c2494c961050613d6116822b127a414c4ae893d01564214288859d069615c42af856d0ace0b9c16e892b12ea25c44bc893712b6035c30a85292e890be628b84e484cf133cabe90d9117102ae4a382f9125624a417c8267045a08ac49e905312c224ec103822d045624f4829895d0306144c4b4859d050a25d4284877d25e625c442786f110d613d46d3931f0156471c9874929850224ac17cc6551252258417c81850a52167410280d7069625b447bc22d1b5e256cb6a88f69b5f05644994981927a08b4115905312b924a6133893d0a1225c247bc96f02b624ca17cc65505f20c644b042f9845a08ac49e90530caa24ec4c042679b5e25cc17c8527128e0824116822b127a414c4ae81830b3a0d2c4ab893b05da0bd44b082e3126625dc3bb84cf05ae256c35390d929ca099c46242f992e6149c4a38209045a08ac49e905312ba060c6d7859d069623dc7f68fff04ca098c17c89750ef633344ad82dd1e950be6116822b127a414c4ae8fff05f216747f6826304ca415c4ad92c50a4e16741a5822d0efe4bbc427884703d224a446150578b3a098c13285270696502a47bc973128e0824116822b127a414c4ae81831b5e23dc82b9050a12b082493050578a4e16741a585710abe15b42b3826320ae256c140896125de213c8d681e8a0af167413182811e9708b4b6a896f0a4e16741a585710abe15b42b3896125de213c0f4815b126d23de4b98947041208b4115893d20a625740c18daf0b3a092401380191256031c84a863320ae23dc7a580a912d217fc8fb90aa91ef1674132892b01ae149c1a582f911ee256ca05cccd0efe4b16141896091ef149c2ce834b045a5b544b7828312c21dfc97782df108e23dc4bb50578c66006401380c71256251c49e8f3b015225a42ff91f720ad42562ce892b12e60824116822b127a414c4ae818304c225d414382dd12b6167406b834b0ae2157c2b68567212a46b60ac8936a12b149c3d288b5258936be6d7859d05020a0c495897312ea498c41088bd258936be116822b127a414c6d78960a10b1674815c261050d36be49d9086933f0a144cf4af1909e0d5a4b6cdaf06ad0b264239239109e0d2c06b821112160b240f4493d8caa25ec49e89610ee60d64425895705b20b944ad893312ee083486c84c912d9254e01b902a927b2584116822b127a0c7c1868193128d24fe2ef87f8927b24fc4b049298d3e598a47bc6a51185202e01f945c8f23196ca348caa8cab0b844ab459d92a6167413c892a8b3b16744a9827712c116763c8932d12a6195406c859c8cab5d244b5459d92a61e4484a940b0c261dfc1a282130a4e08b4115892912ae202c82290851ff60bbc17888f703d24dac9378e9d11de00f42ce8655280a2bc247bc2c5102b0b644ad480ba12a254c3c8940b063625ec1aa893d2e9208b4013856d05da4124801880b11ee42e4288840690172054409880b0ffa36d4118857d235942564a990950f21502e13d8974a12b4cb418b968b12b91e463c88972999b0be416282c724dd252e260922492874eb419d419d8f06067249fc31b12b924f618b968b12c224ee4a3831912b924be1088b04921f5b542734791925e08b448787510456254c3aa827503ea0c543c587910f0a502c28a894b2c6a25ec4bb896d0cee43da497d40b0a2a08b448787510456254c3aa827503ea0c543c88785067d243e4a9940b0a2a425413b8513199a2594b45831706820b9428a827712da592425484d92e9624fc497893b1286243c49e574b92c2251c6498976ad1708b4115830d061e07d43ae968a999b57fc4a5833f12da251c6668932ac935d242b8802b0042159c8dd83e10a0e07b40f783bd08c65a2c3af84a2ac87141c2035095ae9242542b8855f0ada159cb218ed72c91590e00c855f0725502e4a9896904f6502a66ec61319b942461089090a81709e4ba4856d0abe1814a05802708060064b21574981e618bcb455747868e5d16378818b04161dd4abf5743ac96246ab91c529030a0814b914af18c262bc2a03c6eb26710beeae3940705f525960cf8964ae8308b4115832f20a55c463bc931c95cb04dc57251d3853e0c5286cc6a702b21f74418890102ea571c3658fe5825e500a7dec62f2d013b9e188830d1bcf175c72e46d9a646379c97b46d38da61b643b44ed18b3615f42db4e278ebe1d5437049239f7a248c7138fe49d131dcc744835887830f047734e8b8072474a4b2c22d04561c1418a43718a0a1be4292402d935a0d5a014c77d1d15008e0118ec907964362011c3c507863b4200dc371005a008c014801b2e222592b9fcdbf03a55ca610692df296d32ce6599728ae7b16141c0573b88923f429a1c77d26855ce63c486e0ae671aacb9957378e6a18221ccc3991f8d205e1078159102d58f6294963ca48f00e4923432b86560a1ab1ec1372c79122e224848b03ba4b32b9ac6a70d9558be105962e8f331e6403956198d4a586448d51c18eea16c48e04c938ef2324ab97cf5f2e5e3dcab2ac1592ca95cce22495d6a35346a46fc573181523d7ab97c46d1ef555be107956ea5734ae4af1557b841e55ea942c21325095b3e18f96ceae3f196cb8f572d8ee64c72b95c3991e795ca63be8640a1db1034876572789525bd2a4cd4992259) (ReplayFast.packedGroup 6 0x2e945cc85e71751197e2c5818d2dbe197432f835d0c0554362c1823081c30384a9a51b381c246ca1aec0e106b91b4e07086d2aa170384afb550781c25bea800c0e1200153f60709702a98b0384add546b81c25b4a9fcc0e12cf14f9e07096d68c5b03843164b0181c22c029f1c0e129894f26070965c8ccb0384332538f81c24f9a8e4c0e123911ace07086b2a6b70384a834df581c237d21b3c0e106cd4a56070935a9d77038475d520d81c24f8a8a9c0e122a52436070890ca3a703848e9470381c21c0a8d3c0e1234d1da6070876883ff03840ff4e69826e5c2a72bd1b5271d393e07095350771374e3c584db2b5d373ea35949c9aff06b468a45aba58600f4a35459f8b3e1fe2070cdcf1afe00dc0708e570b564a54a7e83bf0d824d5a070c0e11c9d1d863ff87578f3653ca070c0e11afd14be32d829681c314bc17286c1241a1d5c3b08e570dc216ac734932b1ba603840b8846b14c14cae01b9356a41b0f4c72b511b8b0a446a8d4c64f1c05467e2b18698a10b104457c4e1d88ce0f3c5844dbb806e54326c7c02504b903866dd80e123fe363a33cc7090cf11e461768790943f038c4944997807a4fe24bdc5870c6125d611888031002238c46e89718d02155492d49698b7a4bb2299c57b00860e0a297c52f0a662a924b2c04126ad257600a80250299255e048827b04ad25362b4855d0c0924ae3378572922f004ca854815869e14bc3c286fb23651aae1c7838d002615641dc468f8ee24caa343ce1d143e0c6c510448b922e21ac48a889d0915195635595d686bb191caee43118bee17f42b942c98d1e1a1c2b941afa352511a0cec2ad05520abc71140fd833e1c147118311200a484438040279256255c05588150672251c1ae80ab102a0cd419c8655129a0c5c578974112ba060c0558335067225340138019018e16741648261050e188c07e80a9033a25a207ec7cb0fde167406b80ab062e0d2c0d780fd1b3e07a40b68932929b0844102894c902b0d744bd46558156255c4cb896086bb24ac32a908512ca18cc40a8409059210bc05583170a2a141c4b0894712e208443b9835d2d9e1ba44278849267221ac47292fb241a467a40ac709059225a440a8965210a5a4ca8f4815850602ac2ce897527922052aa5c3bb1dad467e166919f23d554f63dc945caa6352ec3fe87ff2627465c3cd8dc1058654c2896d6d505d140ae17382869cc70d84143497381ae4a4a47bc5e716f10cae109877b10f622d429f42c9859219544b042c991ee0cac16480ab102b398c4a3432b8b3a2054319902a859324ac19582c903464cdc055432b902a0b24195896101560cd44ab432b8b3a035c0d180ab062e0d54988833f015225cc28989688593167440a82c90c6602ac130832b12f50b264958709034602ac4ab83290591205640a828312e9205640a896592c225cc47bc0ab062e4cb240ac975225a2054289859d069624ac4a3896901ae14244b888f72e452056495912d26260a0c164c0ab067e25942ce834b12e2251c4bd896b12c214a437481851322186c3b9884711860b2440a531385060d04055512d8a2a54f4495896912d62584896851712f544b62ce80ab062e1dcc989912d109e212444188e526924d744b8840f12ca1c744ae553d8156398e19989568957398c2558a4b09622f42a9ac05f2a6953960549226a6fb1d449be5443ac8e3252a07d40f1181505e078802ea82b078c0bc540b817e55429e0c185259a56544c8529384264a4a9ddc6f90e794e4e3b785e72775409e1119026a71b02ec0835269841601ac93489a890cf012ca1b45bb90ce5ae22dcc5bb0a9616e2653c035194d46ce2d091b2a36346c46da537189921124b845363ae865cca00dc01b2725482600d92088dfb006c37e419980360662987c01b2d0548ee00d923a8323006c0c852d980364b62977c01b26c54b1600d938ca547006ca0a49258036249292ac01b2d5d48c600d9442a437006ca9e520f8036505a89ec01b22793efe00d8fbea3cf006c95151e5803647928e9c01b24a9473600d920ea317006c9184e378036462a305c01b0c1500be00d802e8ae7006c2b94d3f9c6e2d524cec41f1c7d265e19a897a80df16040374985821e194469f494f929e265c4c296cf1339378e1068de2a38f16646f842f385e610b28d6c6450c8e07e60fb81f882e7130c0b950ab8ede4dc282bc21106bd1c763b9871c9fff1034af24215842a486a4adc27112b53d2eaa580aa9bd3065c8e94daf8cd25b12581c5891605265610a966c9303136cb134979885655aa03bc6ad00ed03ae00d82610b3a03aa4b6c3492afd05ce1018172836b06d4b04495b8ba6479a49ec7772c9d24ee3308de892530d249e0456781e25aa227ac779016500ae2b8802b250e248c4ca42f38a1e101a055c93b127a02ac28b84f505e62584996897289eb0a0427a42f3815624f428c856d0abe25b43198605045a08ac49e905312ba24a407b80ab0b3a0d2c28b89730a4e1dec2b382f305da4124862900304c6160c761805500da0fac10791cd2d8e25bc46096d51126256a2b3c22b1ff6255c2b6855f12da18cc302909d0b064114055893d0a2e25cc2ce8615125203dc2b885671d72015403683eb041e132c172897892db25d449dc285125124de0748810925326044958929126e14a40c582110b3a035c1a5822d12ae))) (q (ReplayFast.packedGroup 6 0x483a6a9cc2b1aa63072870c2072671403e6158a6718da3074106831b26713b3e87e900f1d9e569487058219a9232a418d8cd4b03f4eec28e581d81165ea294cd4bf2c264a62c0dc60b09453efe2fd87831f7e462c9b05819acae2d6ac0bd1e70ed15db6bb68768b0172d5cc058b42ab9b292c51e8a512b9a2862af4d5e9172153b602394ecb02b4bbcbcc87210ed1604e18182a6b00f1c5c7805801817202fc01757dfa54e4aa4bef57fbb00228f2bc9c1952f2557961a095e506795fdebfb8bcc9d2b2e7cbfd9807149512fe74a84bf1496131c5d158118c163e1ac07c20706bd603656c831f17cd2e0e18c8b82b0170c7c56058099cd62f7ac03d7fb097712ec5e844f1841a1de41af815b261a1a942788bc6b00b4fbc0ba531984064c62af4d5e917c12f5e568831f17ad600e3bc877317cd29ce5398a18b003294418f8a18af2707dc0fc81932f255ffe10b80c3020d5ff65d4831f15915fee5cf84b3099a291abfcd0f51eaa104486950d588f211c486a43598ef20d62bfbca4f026e2b62bfac049084e4aeabf9d2a916855fc65d992a9170d2e7e51f8ba3096e2e7a4a1c9430681373e01e8dceafdf1aec2d257bb91d25eeab2ec1912cb951bea378232afdb2d44bf5ce6b16854a3e9478bccafd346ccbc057e797522e1456496cf17415f962cd97e38ca250161b69404afc3488c5cc57df97c2292c5ef8bc92cce2b52beec0492f1d5f6e33b86eb1d114a9e5c88b95147a2e5c9538b8a8643106c19057d98af253e2be0d7c107715f5e1e58ea2afab0644a6257878daa5e1abe9c313032e59e418757d18b161a4abe7c3511c6e00bc0ff812705a95f362c597c2a1b7038c86d57cb85824f941564de382b2378abc3d507059149266df923724925e1abe4d1a702915f1e3bc81d6a76312a41f093b0af8b49cc9ea801d07795f0e9c78692af8300749ea57bf89ca0f8a35cc6b90b495dae35c976aa5974b2c79857bd869e07fabddc7590ece1922404c59b101237024bec75312f95ee62b083bca45f107491757b7a34e581ab2ed65d067d5ed62ac85630d2513fe27f8406af6722cc7eb57b18a3e5e2e1a0833f055e561abc4d03102e23e3a827c05700aa413a623cc471cd6308ab63c651206d3d462eb8768860b0c147a850d181c25b1c0ff4305881e434212cc25906a20c1c182978a84b30d4412c93f90bae5e2289fcf0b22ee40f4ad2913eaf5f0c1cb32834f236659941828e4eaf5b096c2ad838caf57158412d4a338d0e28cab32c25904ae1584b3257a9a71e4a5416057a78bea17ec8c5977a99eb1c9c2e58608996f32dc7358cf4a9030564a4093faaf4b012c47452ffa2324bfc7dd5573813255cabd1c4cf18b15e8624d8768af2f0d04bcb833eaf3f026412e46cf8eea1b3abcec92314895e6e0718e9ca8830244a20944eaedf0abc15d812c8e070d3c3b487032edd5e563ad9794ae9f5d3c9fc5799a5de1b82bcbc2af062948ee05c923a860f175c18357958bb61aeaac3c7052b0d5e4ea838706af23162c34a8602af1f4f24067578d8ada157c3015753803a5d4abc5c1ff2f130b4c3b4578781c20ef2183c30704b15e163329286af071254272578181c20eeabbfc5590d7d471e2bb91c6aefb1d6c18182d486b71a9c1ad4fcf8e523f3abbdc6bb0ed15de62ac8e4eaeef03841db577586a61da435e9766a24b3c2c89283d122ed1ace3c086b2aee73cc45848f5ea76312a49d857718b965dbe37f8572aedb4d8435c8572aed70eac2d251a5a34a01ca7b5cf6b1cfd5da610789b285470a8c18a870508b95d9e1a991b324855d662b09758ac831bf4b205765892211727bfc46f08f23dfa793d153250d3c7e78c8f2708da3c7a7e7c7330ed13f0e7e18fce9e373c64792840b1e355d8e0e4854504415d868d983b88d771aec35b8572aebf09742b482ac8bab17543b4575d857a0d02badc4c92c1d5d662b486beaeaf1b5436d87689cf30f4c1e38e78aeab1afc3b45753804a05aaba8c73b068124a60c28928ae9f0c140ff4c7983ea07ec0758c79248559ce39387310ed1566e36b86df0ed1442601f8df29fb73f6c0a050cfab36442477083c31dd51bd630486f50ae53b2e766967321e5008e0118ecb219d59ce1e590de9ec73e04b398f62ae9b541ca7e8608ae970f7424b83e2ae93124435f57458d7e53f2ba1c5f324455d0637d970aae6f02447738256ae47541c2b952bb811e4aeab85c68d2e131e0439e5703838e06fc0ff56fb9bea484c28d56e3885e17ca871c58b2e6d3b2e87183d11d95474e97791d2adaf1cac9c756d3809210a406556c7892e0eda6f9c57b1be553e602a859b29f15b169e480caad5f047c0174f87820a040c0ff49bf93da26c409b89be9e6f3e1c79b85771e693e1e2be85831f0d49c693894c2ad533cc47fd803b29855a4e091816a99e700f467996928943182c2505693807a5b8ab45c8a909a5558e01e956325855a0e2e191f6acc73f4c8ac8f7522c6598c8185679a52a0aa2b36c5d5080d598e0888992acbb066c0cb802eac9f154c33985b2ac93026c202416182c204b2b13d20f020d503ea07957cabef388c58555e5842e4832aeec4711e01575e0758274ab7715e449352b787a22c228c9c5792325231e2c292b690a711e442988c72e79058e2518163029956be3118811236a57ca98cc4c9263155fe04c81feaa6b) (q (ReplayFast.packedGroup 6 0x388c585830f061a19a4ad44a6d94da29c4540936314fd63561078a8eacd355bc7359668b1a7048cb3c58d19616388c90a474186961d02971d2e30c79633e22e963b31413cd63638f34ae3f434c84490ad22165c7c88858cd801a59fa3b1c75b0ebe1d8cbb656498b9a5922bded7bd055157deafb9474aa1746cc2b953e784165c328f1cbc317120c6c5ba511d838e06fca854d8fa3c617b2680cd01223a3f742368fc08617175c1858d8f27cd3dfe37e85049d5753cc2da859b1d553c7e3c1937d0e792ec65af8baf16e64d8c5d84d059e3e3dfc6828f66b19735ec1e88e52b1932cc479e8b88a50701542cd9282b18f276c0548ad4b18b462c39e58c381c207fc72780ed005d5cc61bd9730ab3f4224acf909eaaff0254abf58c19c2a2be46e55565802e5592c5fc5c325f162f6af9974eb177561c8028700b1733d54c5bd0b3173162d626f83e2b1672e1c5208acb17722eb4b338bb6b163005cbc24f63892a564a73bcf6331623a041e68e76b1630f3c1e98f64b15f45742378fd6b11b3dcc2378f1c9c1b1abcc46468f82b21a3a6e2cddf1c1a50846e258adb0e614929c2d315270a4892c55cb97315339ac5f040f182ce03c2a7dd0d321ce102c87a547da8fa237aa32c5c529f50ece74b84791e1903c607883b2a36346c4a394f51a8ca3d4497658a7939a39ac4ed5345812e10128f1d1e306fd4bc682b92f126895a5eb4b838aadaf5b5c39091b33055629613d9004b1472b1c05489ccad7f16943814d7389225afa27fc42d1ae613fc18949bb840a26ea364c8ff0d914a0e94185b4986f30dc61958a18cca1172c4fc01307752cae38b945094ef2d5426084c914cd28ce07a91a68d0f1a1c5198a89063229da588cb2b162162762528998a60b1e34982589b839a0332c4cc1230551625e21580ccb12b184c74e58939df640c48b1898920dd624645f961504e9623ea5d8c1998321e9ac45c62f3115623635883bab11703cc13a568b8afa52ec2cd94b8ab271da48d986bea74f004cac94aa9ac0e375c08e811b1f0e4e9a341c091019d19f642d86c72d1512b62568aa88a9f1a0c2a7867ca68f4e6406c9346831b180c0c65889812259ee138967ab10f48c449b44b38966133453156818c2a105ab36c1270625545e09182aaa78348c421e4cff960a0d7c6748d569933307418d8c6c96232c4464c831d19e130f661e8cfe952f02048494a25952e02a45124ddd9cd62e4a27ec42d09fa59b2301c5690c052bf66ee8afd2a2e336a61ece6b197130de61b8c3d184230d4571844927815236817846f1f1d3776a468afc8f4719249279680893f1e8c24f4ce58afa337e2cd8d90999f2be46ee4c01999e3004672887d19312a1e66f8a87095e12f45224a87950e12c466c4cdf99be29fc2648cd096fb2b540c18b7cb10b11dc8af5883971624745e45881a052103c81a56c7ad8e400ac3fc58722f961f657c902f08da40da904c5d124120e9cc36587b859e0c040ff4f6188d23d828f2c12323c961e65e7987797160c7c5674b1196562c42b4cc62f2d3161d61c491b49bbb446488590891bba3eeac1ac1f3306961ce0e481c103fd61c68898b09206106660cc8504af2b1d7cbca56c3ad8613929f1c2ab2c764f8ac11c40915f1048e0919822998b331430343d989ca0f627e1d76b23153ee622391f29e373c6c7e1840f08223ee2c37cc6b14d212dc631586d8ba20ffac35cc391cd63082c34d5430ad25982bdec12702465ef4153586796962d342588a36b0cb17442025863a02a515c7985855b0aa40c22ead63b271d17462e885d4b0c310648ce585f98b239ac612585d89ee117a938c5c524e1616e7f98af920b561668a7840d1ef5615e88c8af9206d613e88a984f2295615657c91128ba7175c2e99756af231cd4bc85845b08a401278cc0451e31614e3a49338b0a3185466557fdaffa2e12bbdc3512ef5613e2068f76b09b1e04bcc584ba0b63cfc206906ab0930344a7e5847a08e1da2a75c30929d60ab2c22d3db0be53c6601e80411e31610e3ae80d12f2d61065268bd309622f2abc3c75b0ea21b82a5fd787297d60fe1c49639297d60f65db8a41170e503c5d9583b9fa63dd40d690f0a3f31c5c8fc58158ebe1d743379230af0f58e497e5759aeb21da2590c78130292bf657e8b2106362c1a36dc6db2f0d180e2ae86029a4f1d6c3ae85a4998b162c39595070c092c6e6938cc5063e2c6ac1cc10f26a160de5a88b4d096e28dac1ac1ed03a5593e2bc964e9cd3080c73453718ef24dc202cc36b00b15c363b6970cb0670834c14530f81564c3a986c20d261947ce10191f290a7010c42958318b0659aab9ac7792e694e36072938ca3c311e48f0429d8dfe0a72c09c66b30254ac602492b0b05f08249125401808a5002188c311050a009ac16c4f70832156c20280250aba118ac15c5fb0bea0a140138572a75714ac9d55499840a5262b1ec2032c794d461b69350a8c311c4a3056d183265b42c14c61516f1061e1138186a61b12bc986541b8692506a8f9c15b23e5324e2648c9292cb166c4b2582792a216d2c06d80d17292f5e5eb8b8cae871024ba15241a482458ab21d6430859609687b90d308f23eca27fc4ff08594cd633695a9242945568aa917a94f71db499a4a55950229c452a887d14f5608e09381fe853b0a74187520f90521f048f550fd8156) (ReplayFast.packedGroup 6 0x2534303828704e22c961ee8b198e5e1c947b194fc940f292c86c8b66933b33647358d468283406c0b282c105c20b644a68607077e0a1c130835307ba61443ae8c13133a050406682211e2601348f2983d009e613c96598e13095050638481a326d22c941569475038e0424c718f13163205047ce849f106a3414503959e933b3ef44ce8025033961461a994dd0c0e43b424a94fcaf4703cc143516fa1da0a1a0b2d16f02ca052abbacb43269b24745a8516f96aa45bc0b285dd04ee2d4c3ba89c7168e2cb49a68ac0ae8f0aa4153812724f545be174894d22de163443080170c0e059406683af0a12118c5a5878516aa18141a895070d7a2b84644992d168d45be0b2894d0c0e0ebc5a5916f05d158aeb158b42a2df1424ba38b5522de5b5422e516f819a45baba3c50916aa0334585916f9a0a248c26c8ae1191202a45a34c1384e60a1a0b2c165182633de0239513029933be60e8c6718c24d8c6084c1382ca544c04f894d0c0e17745aa8511272a0efc2318b4b17d3406c24f88351a023e9401b82330b3639041f587fd0ffe465c3cd87a72a1216d253fc5610d7d0ebe53f8b5482cb181c0b282dd04ee144428b83ae969b2d045a68b4b169e4d8c59f43af8c0e25341d7869d066204bc2ee939d07c612a45aa8be917ee30746338c1114ce27cc6778c6a97d32fa4c288c1299df035c30a85292e8d05963038517050e0ebc0b2860694ff28dc5a8940f16850b4e6778b95042a2f7a0b2c2e906a64e74397872502ca3444139977507b905961748353059e05941698169225a53f4b4c83de875f181c39785170a2263dc4a685dd14fe0ba41a6821903a659241d7858d0c0a5854ba685610d7e190c1ec8a7794ee5e8c53043d9946e2d4c5a898d516910ebec1a98f7009a641c0308567075e0eb41ec4a7f85ba0d4430385170a2263dc4a682873122163467b827129fa0b4435e912d08ba248c53f4cf784c2145c288983531ee17749b4916f04ea622c90a860d1c7e642c623985f2596612c682959f19ee20d2c74d115206663a458452ab8222043c85f4d57a5561392677cd571cd633ba3b1c7530ec564f610989e4b27725fc15659398b1a0f8abb8d771062564de00988d0b26b4e9c1de593381522b9ac98c1eb23750a9609182a49efb3c847c284711ef964be26f96f4b25b02a4c95cf1d1ef611c47b9592990c22c7600b804b1639649e7cd8f8f1faa649ca1058d79f6643c4766817131ad649e7e98fd90d8e3f52536c9c1135a29b2c92c4250a49648e1d3862b087946e62e5834f23725f4cc90c35105a2541ac8fc5250a3657dc2ab563fa7c258fac6bd00d1d9a43dcc6b9050b23b204421f862b0775646e87890f30d8e43da87dc46b08ee43ea0a0d91b02821f4c401822f164e40dc2bc9032b2373f647c795111fa12c9e59382311e6200ec7c74b27845e40347988f8f205e2c9c81b4c299f1e40bc238903695d330546148c0d26c6309a570cae914364c3457058d78b0e390280bd0171e19407e77c902f22624d548ad41638d6a058a487c90f05d1406ec6b8b03203e15e480d52d59632333c96a8f8eb2330b441818768a6e303b42214c23988a310c52e937118453a2674490d308da43ba61dcc3b16a9645e1a782a4b22b375ca8e981aa6df168c9b759138436074ac88c65128ff51fc118590b9556642c29e590f83de46eac86c34d32055dde29a977686c70d8c3c958f59f763f541e88e92b0fb2d549fb8c98991332244f6571fb0fa5c7ab42d6852f9d0a86bb898f505420c5204ac09500ba03d2c85c99516f15b0e17496c32259642696298f6b1f7305cc7d590784324c3a133c20f04cd5e8ebd18b54b20b41f46e08f0cafab051cbea59039f865db24fcc66513f15a764d6969cb2030ac4b1c4e899d1243727dbc14b1f6d63fe3c59798b08f150cc234e878072010c74358fd8d8e19eac7dcc21265a30e260bcc1718420c645714c1394d257bc6094be994a657bc5f458f9891e1182896d12d09c95466a8c8dc0b1ef07d40f781d29a97352c52258f583e60c0416a58f3812e0e2a7a9c95d029a38dc08f82d48c7b16c431e86cf9ea61b3ab44d68931e60f341e98ed8b1e744541e78efcb1e30e5c9cc541798020d7a464c6151191300686c884a94ab247460084cf14a903b60769416933b10dc4ce58efa2d244641e88f00b1db110c07696a08cdf0ac43375859935a2de21d8c3b10d715e8670a8e4b079e0f346c2519b8ec6128a876d24304e93a268768f5c9a23070c0dd81fe99f320d46808dc11f4932666178c65261a29aa644c9b113ca4c344f74c079f4a340441a8a2d093d2c6688c903730b22be2503c07f12a527e694b84f92f4232624e1c9fb13860c644fc49b583e24c3a494cb19180e281c6898c891a2226d406b892899ef01548cd4c8386363a22545d6d523a2141c5854a03951633dc67c8a0327ce320ac75d14b07a23bbac74d11522b611b48b458e7906a3404c72c3d125fd638e1b4836f222163862cd9514987712bc2648a628d0f1a1c2648b1097db296c5f68c3b30663082335d3b30d3a19ac9f058df98562fdc533983318d5637671b82d4b1b7123cc50570f8df25c3ac6cd2331929635e58185870afa44aaad4c3a507b93f0e3ae8fc2a5c7137c26d83b6993319949464c59acb64bda540d2e3160929fe612891d18b129c664c8c2a861f)))) (q (q (ReplayFast.packedGroup 6 0x3502644cb5519121de4108835f1096212444e88e521fe61f464c95290e8e1c6287fcc5525ee2982538ccf904020f8c25486470c8a0a0c2ee82e909ca265435e96fb14e133e61008283168526e67d28d0127e633e2100c3e309520f7414182d904020aec4dc84d931d13246c028cd2937304bc2548c911372600c669820d27226012669ca51149e26bc523867727a53246097839709520e2c51e89cd0416206e5ad8a3d172a5c345cb438b99a233644fd8a4502b64bdc10591f484035354be882d907c612a41ee827b05060efc40d83a509b20eb4247849504020c5ca6a97d10c661774ab58f1319be63545c5835d132a39ac3718cd28403191c32294d52fa20b0431985dd0a4a5bec99e82ad002e0094a89838b1e264c3cc8f8cdf04021b8c5c58e6b142e608499c481ba7ea5f1427283970952191c32286330a8a206c04f80cd2a26245c0e8808b21fe05ac16096c5051200c466f8a2f137326e495a4a179372353450b8aaf19221de486c884b20ad26e6106821113714ad6c018bcd16c6505c5224cdfa036337a517ccd919a231dc52292b525ed206e272854527ea535435f8a2f17d2142c9f2845d10363854a8798d497d35e2c2914a2f89ca15149fa94d50d7e12a432386450bba0b040c7828908c2148c9098be9135a600cb2b8d4706be212cbb980a9145e2b62bb9cd052ee52fa65c58b87172a628c5f4576984265da2c74ca071cd62d6c51e8b951f22099a503cb91132a281a95ad2b52b8d281e5c88bdf30062e441af8a071095635670a8b091b9504b6013802f025a031ab3cd9172cf16246272990d05d121f65a48b47165a2d3c43e8b40aa17541ca8549e593ca39ac4f94f1986c20b4a6c8d01b2596613c78c8d90ae475ea458c528f81ae038c4e950ff8cca43fcc6d4d4baf521afcb9140f5811a03d263ccc7930e5334e99c8d488fb3336c66a8d4b19a51226bfd8bd7138205d43ec889925ee4a3c244481b8c8e19141ae881b2e9961d6ab29606acaf27544de89c913c2277cb2b89ae99bf127c6808cdf1f4961c62e58f632a0d616ebc58520b0b32e2c9548bc8a01f02a450d4c6d935a288260ed00f18da1bac60e462d80364bbc31657cb87ae10fabd3c6eb0dd2328238cc76d0e315c7e7e99871222611bc8ac56afb27a30aaa1bd7b528f23dfa87fc4f92b2543e60a6943706e129c67358a709f6b43fc87c84711f695a9e20f8f7f0a3d54c62be9530abcf1ecc0048072a9d70c7464f54078afa5a9c2db4a339bae28cc0a4412d832204b2538cc6d185630745389406a757028c031902695fb0d4457e49758e2e25d296ac11d2bcd3a2604c94ea8547118415143b18c560ec2667c22d2d5d267e4cf8026999b0d1c6664afd8f065e9a4bac57f12e918461a493aa854704a4151460f8c1e18443fc492bacf66142169c141084a0b4c1f146878d0e2bf2169c92b0282144c169492b9d120b4c17084d902820a1c84786030a2a24aca52838505b21afc66750e1979e2b3c5c5987721c1333e138835309b2107c2a191b530a20f74c9a82c09257050474482d309b20b84143851504c2180c20483bf0bba107c2838425085646d422e892a92ff3e9424f83eb106924ae1708f9d2e3e0ac496a43a987524dc2169d85902821094272897f1d1212a40138ccf058204bc16c83dd0756123c24a82d30bf21804392892a85a728c41694ccf82821394744828706a60984212841f08120efc16c82b107ba123c24a97cb29fa09c466757cb850e0d4c13087932f9525fe4bf985985c23a226eecddd17b938165988e6b167125fe0a0842b09ca3a2416c985885a762ac53998a705a633a4353897f1c0a5c345255859804e0a1cc84814106a6098420483bf083e109428c974b07ba1e4c688848f092a0b04be5cccf04e26142667cccf093e620ab89d0d315f24032744c14108120efc74484d90a2a141c21285130296180c22e8b4b25ff127c57c92fead2f14540a5566db1160a1a744c141084a3a2293ec2a92cda0a9a744c4e50bba12a41ee83a507b135e62fc962286e3046c253416584364c3a0a0c14126f20f8c0b282e106e1351e5c38acb15fe2edc5208c9317590dc61b884d929ba181c28481410a2e375cb5093a726f249f48da828686e3059417097cb02824de41ee814102ca0ac44a68141287603349bc84a90c0e0efc2ee872f0e4a14746eb84e52d2e1c041b883a5092a35e46a381f92e3e183474498a70c765c4c57b56979bae5a5abe5c165028213949bc974b05c2009c1438353258a3442b7cc0a913a959a62e7962326792c9e51e8e6b149529ce5ad8e6b16cd25fe5e496691489063e0c797ca8283181c53987850282059416c894d164e163445f8861163a64c44bf4f9d97962eec5c5861330b1351e6a389d494e72c9c2c686050b9a22fcb0a814102ca0b64303894d077e3e74170828704c209d40fa98d712fe5be45c0863b099e29cc51e4b2787c605060b282d929ba253430381410f0a136435f8b270b1a21843028b1d069e541ac28c30b0ed12c9e4a6816529ba050426c86070a1211741708709077e0a1c13083dd0a2e0334acf8e3f077a013c80d98e9164e1ff48cb94f73096616aacfd8753115351e5dd8b8b17962dc4848414182ca351c0a04f9da6d264a26a3c58d117e585417082d90c0e2534143827503ea25fcc9441418282518c0b282e105b2) (q (ReplayFast.packedGroup 6 0x61fa3a0d03d0d8e410a25ccbaf176e2e645da84b917551caec4c95f324f91c7687491012022558c7ac47198c6a56aa381c9952ed119a64ca8669041627f2366cfd521e6456c47d8f768d77080c4dd466f8b460ef2334c9952ed22a0a2fbc20b0e81122643187d087b33de47eb81ad21e90e9e7d184111e290c0e204852484e756cc95492a6825b03340e396c4817b17ec2fa97ef15f900b609683e30dae00b413984a905be02f41738d4505ce0a1ca1e85dd29fa18bc1ec4273805a02f409683e30c0e12a416f82e71a8a0a1c2ee841f236a0f62096c12d005a02f4bc8412d805a0b4c39d812d017a00b416983610c0e14541a0412d84e600b4096427387c600b405e83a70f26122419e8341050e0d3c27282e9225a1af40b483030ed209ccc394489805a0b4a1d3c02d1e310df62bd837c853b0df457c885b10ae238c3cd829d208250c4803429d8b6e154c2cd867f1ff102f6016802705c20b6417280bd053a162c39587210d120a1c1f183dd06a644f47b1950a87170e949e0429d817a00b4172812d8e760b4a062cf351e7102f601682e50c065f441f1802d05ca0b4c15d80bd05c20efc26c828707ba423c92183530c0e102430185dd083e151428a91b51e4e4bfc7ce40bd87c600b417282d305760abc17084e5050e0f74ba58353211e181c21580bd009a31e205ec607083e4cdc28f969b0e0100b601382830c8a0f8c1ee80bd005a031426e83ab15fa0ba2062c0bd0bf617d43228027018a0d4435d94fc818b04b401680bd07c60a0c1df8d45018a1b742fa85ff095218cc1c5814b12ba33dc2888405053a311a1c5c6450dae37d436e86c10c661c74b87959b235a3854a77808b013e1cec0f881d32c563712096c02d169503161f18283005a351405e85fb0bea191c3228027312100b605e85fb07ba0f8c3228633077e009c01683ab1f7e123c24a8fc330563854a7798d50d1219bc66f402d85ca02f42fa85ff07c609ec1418633077e139428b80cd005a04b406282bb0562375c2849623080a0a7457f9712853b406cc2792cb195a08cc3ff879b0b6a166cc254201971a2d6c5c7936316dd04b62fa85ff21c5031638e84610e760b02016c0bd0bfe0f8c17284e50a2e033416c85f507ba0e5c25486470c8a09ec14183bf31aa5b5c062802d05760ac46eb85092c4610145d692cb16122dc4869402d87ba5b5c2ff83e309ca145c2fd8397095218cc0968317005a212c44e8bc5053a4c54647412d8a2e03341df80272f52352c28482c10b26168c90482891b2224a2062ccd919a22ff44fd8a4518ee28bc1c58b070a560a7406b89c1051204bc45182c111260cbc0c18c96817b0f741cb83e3095202f416f82e5316a13740628995315212a43b9835f1096213c44e88bd244a304498a8c60818b02f41728283185e0f8c05e84dd316a0b9416f83dd072e12a41418c2b181a309cb579384817b08042fe85f707c6191c32282830c660efc01380bd09b2145406286971a8a052c80d82c32ef636bc4dc8b4a818b080405e851507c613641ee839709520a0c1df82d9018a04b409782bb0cd20e9c20485072e2612249f78cd28cd326b420484a90ee60d7c42587dd192261dcb89412d85b214542fe8409072e191c322827b050618cc09683a70d9a158cbe286688d9b1a4c38e850708b90e9e50b8d4d155e0c5cb2d969c825b14544d68409072e191c322827b050618cc2ee812d0ac65f14334877306be212c44e82d931aa61dcbd4978b1c1e34ec98a8c8c825b0b642fe86330bba0c4434985a3025a6354ac986e321c10a7698a92f714dd031616c8201017a14541f184d907ba0e5c25486470c8a09ec14180c5025e0aec6eb838b27aa0a741d38ce1190228045448c031626141c0ad834901ae58f4673429d872e04bc1c5829d0a0e29b440d43a78a2a0f8c26c840907ba12a431985dd077e0c442c983a70a8a1b3470a94ef15f237cc6ea46cda74e0e5c097838b2b261b8c5198031172a19dc38c8915112a24042408df30d99031610080bd0a2a0f8c26c85fd08120f7413d82830c660efc3818693018a336c6788ce115122c4c38e86a51f711c0e32386450c66158cbe28b8b0cd319a4c6097cc8cd31c7433686650cd20b040fb9796818b17f41ee83970c8e191413d82830c660efc1888693074e168c062812d8e3a118422e82c124264cda062ccd919a233245fe8a4531aa1db429586a525ee186c1a5835d113a1b8c46240bd84020f741f186470c8a0a0c05e97bf075644b4174831106a24a5205ec2010bfa0f8c25483dd0c8e19141418633077e009c16c84e50756123c24a83110e0602f44ca80c5057639ac50340c5804e29c4735812d018a352438ec49f106a00dc66f40c58ee60d7c42488e5018904b615e97cd303a07dc0f89252818b1774215871d1e26337c65440bd804e191432382010bfa0f8c1ee84e5092a0eac3818311091e0eb4ba582d909520a0c31983bf017a04bc15d80c519aa2a0c63d89fd19d64f9c67640c5aed22e5c3b892251172206c66c8a4521b231da05ec5dd004e29c428787d9013e031405e981d055e04b23ecc04d1e2626d418b82bd19be1f624dac9b52f5129c619f97a903ee5a9a100c3e30c8e191414185dd04020b94c5a86d709522d0c73596fb183908062ee828307c612a41ee8397040233e453884d919112abe6a68aaf25ee) (ReplayFast.packedGroup 6 0x1c1413c82c10fb21cec0688591090e2dec19783390e760b84172850919ae2a3407284012446351a243c72901a23f3c19783390e661cec2439675289e19bc5bdcfcf073637141ee466f81a20b9416c85090cde582422084952b2615a4910466f85ca48fc2ed976d09ce19bc1ee47d989521c1413c82c1062e0b8417282d9050a1f6409e804d050a181c18b821d0a86335c54680e514fe2fa428593e50802488c5d68b73219e2ee4bed8b8694ff36fc4d3822b060e62f44ad96270ac215a43b497492edd1f660e885250a860cfc0828fc30a461364c5d819f0926323a382c27905820b8417282d90e0a1f64ae2873b14fe5714ad94a7f81ee624c1df802891cb44ccc4947d985820c5c3ec88e5050a4392472c9a705820c5c10e941119ae2a343a980e5094a0efc47284a31abe4f9428593f908020a1430380f714fe433c5bd8bad099229026afc3170a4613dc07b82850c0e624c8678a8716f72a6477f90e122cd2a6687f840f1e6239f44c48f3e950f2ee45d68acb1482599c5c348e5934e335ca088753094a0f8454680e50ea208746df83172492158412d97970a1608744d38cd728221d4c25283e1249236fc3a88a8d01ca158412d83151e6a0e5c142860701ee29fc54c8a8730823a344278849110623946d993932d6e2dea53fcab51979129635584a513320a1430380f7226654d489f44b9850a12e44cc8ab48fb3040c08280492576074424396752a0a471ca20816b1f7e616c3a894108e0b09e4160831705c20b9416c84a9233e0f5c382873b0e660ce419780d11f9e582453f87d93106357c6ee893d19262e428e3c04925763e1a53fc3d7077e0a1426c8509319e29fc54680e5080246b607b8c27192e43fc6a39633081e30a45d8ce7d2b4a3da253fc56f2efe475a382c28509520b0418b813d01ee0a143038c27077e12a41608317043a13642a18fc31e26269c66b8a8d01ca1c1428593e5319e100487f8c972c6625448678bb11852103ca0286751ef51c1619f85232b0e62ec38298bd12b6199453f87689f87040c0e88fc317d1467e254831705c20b9416c828501ee4ac44179303071a02942738cd7151a156c65786ab2bc2467c19c832f1f9e351c2488c271ee6103c8a3519f850a433c8a1828501ee309c64b85b12a69450e1428bcb17262da45268be520c71a9c10686772a51017e02f816aa03b418c80e83eb1dc1401e0ac9006a2030c5c36750ffa0d640a44c48eeea1fb0f2c7b443d58c2a0f5231ec2852c162e745e5863d179943ae5ff959a92cf2e945cd8967170943a616c8ce89f273fac5848f92a1cb56cc09e4ddd95aa4aa45634845862e0a1464d8d5f027a13349268bdd172260cc59c413d9c0a5fc46ee8615027900a601482e8827b62ac2f3813c87ab16c44d4884507a9438649486c70e820fac84150cf972a2edc5f18bc11536259a674c28514e630746748b2704ce433c1068b90a19f3074674826721b22e444258cfea0231e14077873c99970a145aa8b2d16862d145a98a370b6218546594beb850a637c48e8a5917d6083cb8a413d999604f45c846cf98ea1b3a803c34b177a2df4bcd402998ea00a2367ce0514e633e45488615183a16c44d486a70d9d3076c048b948c7330740ff4029862e60f47028a7319f22a4430a86390bce62ac19c8a310fb216c42658029172118e631c813d17293f0e183974f2ea659ecbac825a9f7f48ec30580912f2d3ee635892909f3b58445c94f6396862d44b828e6a9ec3150cc6d4f39817248ec305968e9e6b039c07497b92bc13c6601a97d89da71394b4d84ea9bab124c7934dc58e523f3cacd97829b672f0c79e8b3c9b4f520c5cb4d91970e4cb45d94d5f947a4cb45254d4b8b36090a6a4ce7500ce3b1a380c51b1a821c0427c92132422256c18a4d418ba2578267cc285149a2f745f1929b172533deab485b699e3316c62e85e7188133b60e790fd1a2133ae3aa875d0e79339e4a694dd2e892dfe5528b7e99130a1407b95352ffa32248094ce180aa56ea66ed5f32dda4fe266dc98b2ffa336637d8cd58f0a1cf2669d6f11ec133465648ba5170a33745cd4ca9a3660eea559d6d528260ef2281c0ab0b2263121b1cab3202907e639983628137026c28181f899330edc1da80132285325e61390331eee3246ab1914a991f027c993808b1f0d32369fb8b5699133b4c88095a521c932068199021205e471c8014c7b9cba5cdc2b497bc98f32f3c5c58bc72d9e2b3a1adcb9d16ba2e145d38ac906b62ea263bd91d076d2c5665c8da7162930bec0590532c55309e89b8eff206a56948b34c1dad1e5972601d00d21e63b34ad290de97fb163cb014bab81565dc2184d62b06112e264a1830c8a07140c2024b7597122b3418c8b74962715648cf4b0797ba16c45ef4aafb0160c26bf98b508133026409183092ebd2a2604c83091b66545a541c58f2a811d8e3b184a6945f048c5174a719abe5f3a537d669294929b67358ac6945f6264b1d9678942f0a041a04a07803a5ee2500c27531165a1a182c30521d527f62c2941e937736fc91b977693731c5c86749b5885a13f48028312935b24a481f857f208124a62be85790aee410a3c8c5c50f2124562d8923291472d4c5608b4516862cb45aa86150b62081c01448638c0e253445f993a9037163445f47d9972a4cb45ef47d1ab2e00023b8c23306ee))) (q (ReplayFast.packedGroup 6 0x27c26c8461077e03dc24383d720361b3c2838c788d9f127c4938834890f109c1ee416789520abc14280f702ce2a3466b80e50d9e59f42ac85610ac6423c12d964307260bec1ad8017033a101c36c848730191b6625482fb01ee1c742d897f71f651b3e25486d9084a1b3c76b97fc8db312a436c8cdb1dae106407b82fb301a16c464b46d99d960d6a0b3c21d055e08b408180bb0182048c017816701c210ac74484a92bee109c367987931ce336a367c15f06b5059eb47816709cd129610b973e84e709cc1728029055e0f6ead985f884e70b641728029055e09cc10e94110ea60f6c2858b0b094a0f84b9f866f845a040c05f80b92e06048cc0d805e894b18e41c793271b7e502a1edc27328221d4c16c82e505c200a415782850c0e148c1ed89a7151a335c24e83bf07c21294c6b98790cde1b36c0684c92ff519be55a8a871635129679a90bd09451276252863887b750443a8822d2cea0f6c1f083e300924b948e38199093a5a4a1edd4110eaa08741ed82f30c735a2433742f3a5ca4714bfa89372ef109ce01482af05c20b9416c827904e60bcc10b973f042e08b408180bf0246600427584e5075a3ce22fcc2e108cb0b9487442f385b20b94170802904f21494139c2af043a09ccb9f8273043a08b4081812330020bcc0df80e085e708b410e81233002013c05f850b036a3ce491f846509ce0efc1ee88610aea0a1430380f705e50bee142914317c50bce61390ff2c6630a44938e932bba3be2139c2850c0e0abc07b8273151a335c07280e705f60a8c2b0825b08060bcc7ce980d090e17e466d44878b620c163ec8f7685e70abc142860719ae2a3407280e7054615842018dbf134e433c17983d7060a2a1a179c21d055e0a2429197770d56388c247815f05e50bee17d84870bf313642b6d8792ff660345eb930d158e60645cb4487951a0394142860719123b5cbd682850c0e56847ce980d0b62121cafb86cc85f703dc6014273855e03dc08182fb04e615b41df84d907ae118460398788adb0abc13983972a0a59d410e82852ffa15b4ad680cf00925fec7ce980d0eea16c436c8bd7091e3404c3c456d854643442b18e89033a148a139d675043a09cc1edc2850c0e0f6c64442fb850a181c157825485e703dc6038bcf148a2d8c5bb8bcd05f62b3a151c3b909b20ef2139c4d907ba5a4cbee425581ee300c80690511d9a43d44c483bf02be1aac02495ad019d00a617082e505b20b0418b827900520954289827305e617e4ad983bf065e102407b856d054517e62899101058115b699e8cbc862b1cc439385f92ed90bce28982f307c610a4ad983bf05450bce28986ce84e700a412a851301a209e416082e105ca0b645bd851309ca034427590bb09520b0419c832f062e0f5c39d8fcf092203dcc2c827305e6309cab18c2885e728c46ee8cf91c0a2c9c60e985914e6185449e900684e737745938c1d30b229cc49e813702b22df43ed4255805209e417082e505b209cc17989a704aa085c9f2851527f20c5222bd68918ea115a18ac4092b6603dc65e425588120b0407b833f04aa406c1f1968908ae31d46df89a72822335c54687530ea2039431c97ab0629115e22b8af920be0fac76e4457a0323fd4ac28ea484ab0b0419f89a70ada24cc5528c752f62147c1c383e1075a08acc5d845908ae00bc12a9064926715b418b97de8adb0cfc6df89a71e2603dc10e941119ae2a3421284190ea61d4418a98bd0ac215b431c83bf126603dc3ec992712525fdc36390371e020fac83a4639acfa62722b6c0f70ada0efcc49456dacfa44cc1ad42f3813e030c21383e32d120bcc63a835a85e7141cbf342a381ee624a139c02904f20b0417082e505b20a1431c89a71b7e09cc02682a31da613ac272976f07ba0e944a882172c4e4e342b6978d05e5254619f98bb0a3d13f65d192a917090a8e28a8a8d01ce039466b821d1b7e269c2548285067e141c2a18a7f062a610c27e978d005e5dbc1518f6109b20f5676b835a84e712a4160831707aa145413992a7179229cc5ef8be120c6292a4a7c6772a4d0f5625482c1062e0f5428397de92673cdc3a0cf311cfa0fac79f43d58a3e0b0419f82eb134e3c4c2548409050a03dc10e8cd7084a10642a1874107aa633c26c848f0922253c1ad95a124e23fecab1909287ab1d041608543083210946df89a708125dbc1ea8cd7043a12a41ad838709b2589c2ce896f12c225dc49984f112d50f561608379077e335c10e833f05d636fc4d380f707aa62f4bd785bd2b4232042438c9712a2373cab18583001e42e44c28fc887ab0efc27384a9050a03dc18a875b094e0e5c1ea8c290fb2373c3b28a968fb340cc648916687ab2f345e583d5166d1d062a18cd7050a1d04c67848f0fb1253e183895b0ed11f6607b8f7717623cc23a0d92b18f118e6014827905820b8417280c3067e109c31c98bb0a0e3b4a31cc0290186147c17282e10052109c80d82c101860414081809f01ee18e41df84d916021cce4bf8c788c73030c06080bb020a040c04f84e70e6618e424780c3013e5f9cc738c788b4316844c346399dae253c31c47338c16125c76b894e8e0b2bcc49344879e0245a41e59138805309e416082e105ca0b6438284872d120f8c33795c5005119be80d828501ee181ca9a901d1f263fac584903d1d5240fc3a094aa890f) (q (ReplayFast.packedGroup 6 0x58ac0af8b4509f60f8c254825484b35414b3a810502063e1c63d928b02d630bcba5815f31f503f6a829675020a040c3c082852b8a14246e98f070dae05ac7c393c90342619437d991d21d65c22067c7810092033cbc797531ba64e54c0f40d180560184014828104f2041417480d1059e03f47c341bd82be08b4ab08af91d3d03f606897f5266a406c1428b55169603f468085b116a5034617496d501a2571469f90f1185e5cdc6f393d703e65b9439e40d181a2144c89640d185d25b54a8280d1203606f4896422d890e40220dec50909ce117c1df80fc81a312a45aa809f0092033cbc7809102a6414c6178b4b15c20344be38a59230e4c2a068ca5719263052015c06100520c5c015828105be1e0419d827902060414068822d0602048cbde8f872cf201dc0de85130176030421389250c1603846e141bd80ee12a42ae96752d26475c26d84dd092e3b5c27e40d181a206f4213819e81a3034428980ee84ab25fcc2f40ef89525fb2068c33b0df6566cb0f95872cea0344024851d06761bec3c08dd31e0e32a476b8b4480570184014828104f2040c082833b05d261ec39d82e92daa0cec37d80ef037a09543a9875f04b2109c210968907c61644015979484ab0b54afc822b24a906f619d80d10092067eb4483e3168903be17496d5067603bc89640d1837a0342077c5130a12541422f84e7077e03bc80d80fd81ee25fc5a540ef80925fd4068c0cf01224eb2030c28101a203bc116809f0052602c0cf82790206041409180fd01760304017825505be5e1c71392112f7a0a94b3c85630ad2199c3b58e5d30360c4c0be81f300c210a497289370fb60ed212ac02901de03440cf80fd08ae602c40b40fd805203bc068819f08ae0414081827904aa0b7c15280fd0a4109561748255059e5f7222bd80b013e5bf4a0882e90ed60b3c7c3817d2fea10a6b4483e31f6e2c5212ac3e30c71067e01480d101de08b41428255017603040cf82df0dbe1b5c13c8103020a24acbde8123054a28bc37f802f1c4603c418981f30ace602c958815f186d067e12a80c1017600a406880ef045a0ba416782d11f0e09e408181052d0a29c4027819f04e712a4557419f9512602c04f80f704e6067c214901b02be63443678c5d15ce3094b678c5688530f5c6654273824e02ec28381a084ab12a401480d1155e602c142860704a903be14080d101de00a4c058167a1e2635c76683d321e503be014828501de285c303828130161024214827281df027c01480d1015603bc16e82df02060414b6a816724aa0b5435b84e7084e44b480d83bf01ee3c9c2838732875b2d4c5ab8ac1168e2d0c38f8b4a82cf44b4c05825481df034401480ef02ce102414082f3b01609ce0af971282cf12a4140980b04aa2aba077c029084e0124b3a9505019e023c14082e91f0e05ac26e932681a3285c014c28505b20b941708029045a0abc0b380d101de085c25280c3017e02e40df851104e62c2c17994dd19ce52849ca84a1126e0f8c72742f3894a1444585851705e6144458580c3042e4c9c8eb83e11b4619ba139c0b9017e145c11682e5037e604427240ef82ce00a417282d901de09cc1d6845707c610943934457ab8a03dc2fc8409084a406c22b45f9ab8a36fc14280f70bf2406cb448c750c790eb6014816701de09cc06882af05ca0b641d68731084a0f7439797228e63144c41743ad8052059c077827301a20b9416c8285129a0eb45928727850a36fc2c694b310c50eb616c82e50052059c06880ef04e60eb441745f98b1a0e4400b8862875b0a144a680f70a12339c58c8b0b09b2512480d8ed712fe2e72139c2af04e60a6eae282e105ca0b64ad995c519d109ce15784a904e6144c2fc427389520abc17082e505b217e4284901119ae2c2c00b8025053610046a39223071e0f5c1df91ac81df059c01482e105ca03bc06080bb0a2614342138b0b04e60bce1f19689124631d461e4273845a13ac27283dd2e960eb2077c16701a200a415782e105b20a1413982f30bba54144a680ef055a09e49eb83132aae388cb248049126e5a241f18cd08c7b41bc81883eb1df50bce170816704e657140688029055e08b417282d92cea541407782f3077e0f8c97297f5009224dc0678091062651d40cc827919d2635c57f8a550c750bce0b382732b8a0344172810518ea03dc179968931250bce07b82f311c911967c78fc71faa5694749427385c209cc01484a9055e1192139c02902ce09cc2ee80d1055e0b9416c85090f0a61249ca8b0b2f521a7c58c83dd1dae03dc603863c84e712a415782e105ca0b64674821d2022040c091416780520abc1398167018612920b3c27300520abc14482e105ca0b640b3873112661c9cc3c4933a1e21f6c63a47278d9a1c9a40bc0c1017608b48788c75154a0f8430583ad875a00bc0938f868e6308b410e94110a0e1d4c5858731134e128c2b687d98fb21f6e1df98d68fb3269c07b89bb13323b3a398c0bb0182109cc0d83e32d1226641ad416782ce12a401482af0bf11c9eaf495cd301a205c5394487a09a0fac764416784f209cc01482af05c20b9416c8285043a059c26c84870e62423c92487268e632a340738cd7043a4e3426c872707ae0a8c2b096428e4f03dc36cc56d1805121e01482d905ca0b84139827902ce040c060821d271a08b4091802f009e) (ReplayFast.packedGroup 6 0x40346709050845b03dc1eb84d90db1068604780c300520aec15882d904f206849d38dbf134e102407b821d0a26335c5468cdd061a582c17d835b03f243c40af8ecb2c06156415141f9970216c48198f770eca426a061c08f01862aa401441a198ea33a2047c06100520a1404789a71b7e0a0413c82e903f2181c4a681a1042e58a49ad8517020e0394c7993d526d25304b6a8ab327624de41ee8ed7173213a471d41f98502023c1d781a1005201846df89a726b6085c08380e503f258a4047828105d209e428b850b080208b49118b46845b02ac08380e5134e03dc02592c9199e3d4c2ad8ab30eb6532c6fb8c0283f306840e78028837b052c01441a18052023c0a5419784b6095c2eb955e832318548b9408f80c200a414282bb0562269c6df80fd011e17749c394dd1bf64e9c9bc82e1050a0f6c66b95c505460f7476b898b12cd023e0308dbf00520aec17082b105b2375c9d3808f032237ec6a39223208e33541ed41919b7e1494c59821d19ae488c201856103220f8c0cac2a307b90646b058e4f07a9023e6eb82791b7e0aec17082b101ee012c82a92c92a3a0efc2ad825b061a351c0c88ceb05360f5cb048403011d06466a383bf1b7e03dc292852319ae100c282875128220f5c0474161979616c45e640fd828a051c67640e7af2a0b52030cab90051013676190c307a242b2017c77b17c500ae3a58aba80530a04017802b0052144cbba402b80560134252802f04f20a04014806109525714142851d14ee1be494897090d6217745f5986e80c300a4015828104f200bc02680612eea129414280f7043a57145468cd71a8a136407280e729ba2ffc9ea924929fa0b446178c0281cf335c2848a8d01ca1004ae28f070f0a0efc252873d0df6351c91183d701f9018614080291ec60134017802b04f20a0401482852b8a335c030872517fe53f4acd96b505d1018666b8509151a03942008785094a0a0439e86fb00c20b7c6e98b4c80c30ba46a380612daa488c90a86ab1acd034625495b31f7212aa026c02900560a0413c802f2eea36fc4d3821d2b8a144c2848517151a335cba8833b01ca039c200804d02c203441df80fd81fa2d2a068ccd7151a0394200838d01a1058640a82a281fb03dc232808f15ca2972026c729050a156c65798bd1f9e566c0b08942805f00ac014802f009a03f20b3d01b045a06f457c8fed00aa3a7a07ec281094a602c0b3828104e50136026802b050200a40178279151a039c66b821d094a602c05589a701fa3c1c174819107c60f841c38ab30fb25bdcb13419188121294c0580f7077e300c1eb971281fb1294c0580fd2dfa43c41748a8b133103f6252980b01f9058616882e881fb2a340738cd7094a0a1407b8c0325c6228a026c02b050200a40179775151a039c66b84a5301603f4b7e8f0725c6013207ec285094a0eb45aa404d850a181c7658c88805f00ac13c828100520c5c1a0802f05be013428a80c196962d0c51b93dd16a1013601789a72bca03a407381ef067a36fc1428607009a03f406096eb108a0f8c36f870081fb03a407396fd0f163c1c36b92e31a82034676b97e0809b013401740c1850a0c5c09e84a907c22112026d775050a1b044d395e501d2039c1a096fd0f16374c783850b25c6633c052901e805f0d044d395e501d2039c0f7833d062e36fc14282e92efa3d2c017850f0a2a07e40609627009a0e1c2758c752ec244cc27e40c1853e0584b6a98ce817729dc07b96c311c900be19e89a705d25df47a595e501d2039c0f782850c0e00bc0269627053e37a4559974307ba3b5c618406189ce12e2017c02f075d013e8398eff07d640d2017c2850c0e0ba41a089a72bca03a4072850b080200bc1688b0b00c21aac1eb91d1009e619c55a4061934e579407480e508020a1430380f71ace013c03083bf011f2a64613406189ce1272017c9a72bca03a40728401050a181c19e977d05d6039c07b8fef05aa5b54559825b0ea6633c2de855b071a0efc017404f96aa312c6118c40805f0c1461389292ae22a6464091f70e8100ae014802b042e01841408279020600bc02780bb0662144406081bf2036085c08180ab0a2e02e405f80f71f0e182c04783bf01a20f8a060c511017e030c43093950ab633ac910893710f9013e0558103017202fc027408f8a2e2d14b448ed7092e138a030c02b042e00a407b828104f2040c017806105be02ec047901b0182064c0ca80cf168a0f8c78384dd01a312a458082548183085c08180bb011e406c03080ab017202fc07b8f871dce182c06080cf168a0f8c1ee84a91d760952067cdf702bd0306b7e850b09522d3205dc2a52f7a064c37f8c7b0625023e04797370326513a047c0ab018602fcb8e808f03e606440ca838f0ace21f2047d71d042e018404780ab018602e405f8f870c1602ec07080c107ae37dcc1b90f081835a441c840bba56203bc1f0408f9e0e4ac2030c0ab020602e405f82e9009f38dcb81402f83a200ae01480f700c200ac06886c105020b7c3c082790206041404784092ca202ec060842701fa634c80d80ab019e30bc017804f037903f66f38300819f454c0678c2f2c56065cb9b40cfa036057c116897f0539023e08281030f020a14a8280fd011e5ef4b3c894d19d5023e08280cf2a0a096404781a10df6414c180d3d72e11068680d80f70342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f456341af835e26f41428ad70b62087a0d7c06b041605dc56381af15864704b5d8ad70fbe09fc8c687ab157d06be0bb8ac705ae2b020bbc20b00d613443bc935f2639006e0d78ac900362b6415a8ad7050a188c4de8acd01b22864035820b246a1f1c3ee96bb158605dcb88925705ae2b1a15aca19056a26f400d8ad90c1a06bc56489a911de1f2c035820b24d248d406b8300856b006c56c81af159216c43068a19043f0a046598ac680ef3dfc291401b8eaa1d7c15a86e100360b942b4855b043e0f6c56a89470d36504403b42b59432006c3138acd05ca0f6c56a81af15921d9c3ae875509b62b448e482c880370b9400d862b159a1d543b3875d236628641ed8ad5035e2b2415a84db15a20b2692b814b07310ad650c81af056a2b2200dc21f07b62b5416884a909b6006c50c821f15ae06bc564876705be0b9c0148ac3158e4d0c4de401b959e2b4450c8ad7128e006c1648adb24ae052c0c68fd70bce2b2c2838ad321ae5cea168ca19035e2b243aa875f128e1b8416482b5a4ae052c56784c71fa5087e1ed8ad5035e2b2430682850c4618944de8acd157e036450c806b041648d43e1887b2e5610d4568839709b601d40f68142835f1d5450c82fb035e2b3c10f89bd282213641c88ad083c31a9437484492812226c44e88af118a0784966421f843e2b5c50c82fb056a2b3430680d9060a2b4426c82d124960e5c563944308690c1650c8305035d0eb606c820b192a0b565bc884f0f96220cabb80fe843f2b3c1428a1905f6187c0d7875f0992087c56580cd075a142456d867705aa2b4426c95df22ca07b487184a309ee2ad216ad30d05a90eb650c82fb056a2b3410f8acb035e13243128abf15a6390c1f39349229221fc26c889d2d822b4210fca1905f6141c569851314320bec0d784c90c4a2afc1a582b5159a14b43068adb0eda19dc37483ad158e087caef8ad10d4a1124a5e43ad95b60a144de820b0c4a187c3ae83552a5229ec35383170636602c5618ac50532532a0d7ca1905f61d7c4a38ad9035e137c30f86212e725b3400d82c924ae052cc0583411f6506be56b8ad9128e286417d84df1e0e573c4de81af15a22b3c258807715b60eb4565850721ae2b4c224915880ef01dc345913d20550eb6105860d0bce2de41d641af89062b6450c82fb1e0e26f415a8acd01b22b5c105860d078e0b9c563877d125e2de498e884f0aee220c0d78434878f286417d82b5159a3c1c4de8ad71f9a0eb61738ac6856b0f1c15a42fb95aa0eb417d8ad8875b0eb456a42b5856a2b541edc3ad15b2286417dc2fb159d0ad650c8ad1056a0f561828ad887234c341c84305959e4c3418242b58c4618bc15a43c7874a0b421d6ca19281e0c1614e8ac685f71b0429b84c3075a26f418282fb15ad0eb61d684c3159d0eb61408a6c87230a045634305841e1dec3068949128a4b5c20b88b51176230491c887b231a23ac3208577060a2afc3178acd26424edc9cc940d00d2103c0408df9266202d2182c577041e149c1a580d71216498cb8b810100aa166c2e2803300fe01ac2db88cf232e1e540c393bf02ba1f92180cabf0c5e2b3217dcad509860bec56c82e714d90beea0782d585062b1a168c7550ebe1364acc42b59e0e5b3414342a5a6f6486214fc28315ad0a761708ac0853709dc55f4273899e083c95c817484cf171412742598b0e51fa12ac5870462200c471867f2862193c85f422da2a65b8210bc2b5029d07e601b941c80bf125c02f41bd857664020d8c48f0d7106861a4834518e5067e1d886fc820f01ac59340fd8eee099a072d3ed19a63d9a060d1c116d902ee9d382a2811f081405481b080c301841e383d31dd901868a283c91e2100a603080fd017614640b38279011e0b7c1728281005236fcbff80e50182041c335869d0ad24172083d6ef061a37da060c0bb00c2145404782e505020302077cf3d2072455a030c08f05ca0a04014828501de17740308279270e4e740a5962917fe1c94acd83e32d12041a09ec73b270d041e1428bec81df023c1728281005202ec07780fd020e5c2428b9787039a12a44ae90472446311a083c0bb04f203f4077808f05be0b94140802902ce041cb7e9774820f085c08380e51b7e0a1425486df0dae350491181a10cd60c340cf95591a8a04f20d0c92b2ddd067e335830d019e2e62077c08f05ca0a0401480ef2ee9059e014808f01760b9410b8103234e399a077cf0720a9030e03892811bf102ee04782e5037900be3bb802e811f00a405d80c3273a067c0b3808f0502145406180ee82cf030c0de40fd9c3600a2061c02901860aec05580fd042e05140a3962681fb00a415882bb04f20a0406180bb0bba023c204828501ee4e9c6eb93d51b7e0c3407e83bf273a0f8c1ee816709522bdc0d08a3109ca18ec1d281f883430a142898cd7211e0a8a07ec2b10576375c9ea8dbf061a102407b97a5034203f40b341a18342057a0fcca8f16e9068614280f703f22bda07ed7fd1af2262a05dc2810186023c014828504f203f40a5895d299a4cbc4d38dbf2d2e4af428785190f2602ec08f8ccf27c6012c4da40bb85d22acc05d40fd8052030c4d380fd00520aec1ed81a100524e9c6eb80c3011e0aec16c8cd7045a590c1f183dd0ac20a8a116c513077e02ac07b8387045a504420c8753322a15b438e90f71d9a) (ReplayFast.packedGroup 6 0x19448d049678a222c2a413c10f0ca2209a4adc4690ac90e6e4ad85250a3a13ac1cd87811f9e4eea4adc5250e5a1c8c1cd876892a3142c9bf4949838e3754b8149478ea206624a2cf8701911d2e40188e3100a0104327845109f11c0e14293ea8de31d2c7bb418b8de2062a380c36f0e0107de0fa81f683e31bb40f846b58b025c621d4c57b2d49008601083a88ae315c435a430b8ea20c2a334c6690a6e1c0a35dc2090d7518b6142862c8543157415049438eb635ca49ec35323c90bde17b8ccc926f486467f45c98b9246e2499d5ff322924962c08d8e92471044c5748f788226232477c34f2fa50ea600983a891db161cc8848e58af263f235ac5630d69231e3c196d686171d7418548a38dda2aa2279c4f32c9650223a4c0d9030a0f9c04787e710f622b4219874911d9226eabf825a8e6f0ad424f47218406081410389b28df340ccbeb902087f31c8410d81ef03da492c212841f0a26141ca52860332725a2439b88111cae0fe43af801d004a569c37c4737affa18b42ee83c68e43492c31685cf0bba144ca5299390b1a5a248dd8515083e1d5482e97fd10220f1a316d463005209e439b858b294a18b4aa08a6e8c5b1a34115858b0f02173c390862d14de096c01282df2d2921fe3c284d92ea90c862c6832089e32eec5228b8b166e2f342788bc4819f0cf4067486382120444943915a908b00dc0208e92896f30e461a8a5b05ce12dcc35481787a63bba083c107314d17e623885f88eff1dfc3bb877919751dfe684877f197d031e01880c71e25205640a90330af6405240ac57d0b124452405c80b0efa1dcc692480b99861dbc66347df89da528a3edd50110e51f661e587aa8f97103c90747ab80ae00dc0fc8233124e4d54290820b0ffa1dd4a579524848700dc11a87ff0f3615f42cd83d11612538c121876589923902121c59b00aa00dc11a87fd232e090c3ff879b100a1ecc2be83d129c601c47088e410eea58ba3b0ce7d21fa3dda3a9d13b1e060f2c8b6474b881e452a0cfc19f2ed91d06858912b2a9e3f02399d8a301520c644e546b58d6a5902398ce7d1db2103477747279ffa04e238fc2bf016e052c28b953a8e3b622c8a08a008e0308a4a6f46f987c631da37ac8552626215a250c7530eb61d7c25046ed9b96073436f8e1524ee011ca8e96710812543c8ed46df839a109cb3846b981ee1ae20c5c18b27490a3e376828f27411b66976979f03a51b3e8f5808128bd19ae0c9866b061907de0f981f72e9d1ae66ef8dcb1ca628b46bd40c5818a3cca35bd7d52f911a7601e94c28adb17342b6468f8406081c51e466f86920d145ad4667807a50821bac34706e9190e36b84e689f3193c6b743758de214a4b0c41f1839a2aa205ad2c3100a1efc3fe91ab007a170c04083f325f202d42768de480ef1e3414280272c1601dc2fd87350bea5e6203bd60b00ee5124a6a878d237607c4b56924b0a465a245ce944906ea162c36a84f886eb5ff4ad8928d1f620b941a04077850a1e34b569897237607ac03b94492d1262dc07282e5186501de9fa94d5050a009c2c5837500ed13e614280270cc213e4c0b4641922e4474066463db1da38fa20dc41b260518e6c5888608c57172c37a46278012018c8834251804a005412895d68c43163c714461f88f2231a305c1ad003517e601a95108b6f37e4a79879d288e432ca67456d8b1a106c302456784c24012290c57d29760f2c3b045018afa1d846cb413d92f210ac09e44fd8e7613a6212860689bb01fc8ca87bd11ba516405a831d2cd512fe25f8f111dc60f3478644bf897e0f3c1e89178897f44ac1e9912689735db465444ab967e2d145ab8b51138e1a3c51b44a18ed21b4c9c491cc893b519c3ce4487a7121a648e6866130351196076864288af1e0c324444381fe5c5c33443738ea60dca21ac58328dd10a61c6838f0ab2627a1edc7c110150f5601e949723d90f1e5cd8b85139e42445d243ad8dba55021ccc61307590e46b7c8bac81cb0394b90430596aa28dc5a98b45165a087c4e3430186de46a217dc3e107190b460c292da85931894b1042b5839a5eda03ac2b5077e582c25f8c9d09520efc204814303da01d43559688856b0ad400d83bf2c1612fc3c58c9d0d6212a420491dd0592131c4d782d105f6188c2a481ef03e22604b0b87690a02148a17dca51015208145268e39215628f413b8a3485a30efcb0584bf193a477416484c7135e0ad420480cd003612a435883bf08125cc4b16929085930ad420483bf2c1612fc64e91dd019a006c52289d5015201ac73e42b5877e582cb9384be853f0f9c3e1887b25d10a7648a892e8037006c50c429b8ca2043c7ed401b80362b5456784c3053a29b213fc39707c106be10684bd2779006e00d8ad1035e0f5210fc0d70c2a49a200dc01b15b206be1728ac0803706bc56b878d003506be10f827f158d006e0d78ac909b250444de820b00360a7c566924b158e1de41af884f110609fc56b829b072e3cf413d8abe853706bc56484d907c109fe00d81af15920a7c56684d904fe0a6c565429f89b20e94922990f08850a6e106861304fa0eb456d95c5137909fe13f8ac30d4e087c5638c95109624042898adb2eb62b3a13fc2d9158109f630988f6843f06bcaa98ac8835f06bc10f89bd02ee2b1c14f86150535087e268828515ae16c430a8abf31b2)) (q (ReplayFast.packedGroup 6 0x107620e955c8c2f37d47a84485878a5a32014c08900510ee6044889a86a329ac18f8a1a869f193c238811109090d3610592df25c10d0e1c8801a85ef0d2c464426987a2459a11dd36507b902be40188e309f1022e04085c30fe9022635c808b011258b42c78e290116109491b943e8113397c7298d7b06a2372c04480ae83fb580c2ae943a815f377c2cd83b929761ffc3cd85b3246e1d62044c8190796372c6ef8055077202242d886c5015e52ec03687fd232e1e9c0fe86b92f76022a0fec6b901161d9c0fe834d150a415c42788831e7a2a841c789c1102102be3628351103216c46e589bd095200dc6ef83b901120d3403582330ffa465c6e08159015e060411d8249850a273211dc34d246e27fa0c0d6bd296d02be6ef803704661ff48cb87a71b82209440386c500aa166c1a6816f03021944087954f04760db4007892d06be211c41c80af04c6099417b40af84661ff4412954f021e200c47188050f7e53d4057897b267e29d2057c6b9011604dc1c78409015d08ee6ef82250ff21e5411d861704921bbc0c480db1ab625b20c0c16f1bbe00dc11987fd232e37040ac87a71006238c36186c500aa166c1128343069a571c419882d1062207c423835f125a0d3c34086750c9a1d34134941b0f6e1e540c08a748d03377c11283430ff2185c13581e701b623143ca86e702661a021a7cddf044a0d3c1a682650c9a1fe41248b6e925b2634142892c8c9b0d0c326864f118a358ca3b8d5c942f02843ca42f79bbe358417b4a018b3654c24decddf0b36392c1e986c7265520666ef80551b960ee4a5d89270ffe03dc3cd8e110eb318cca1e43518d724ac404540899b9626f404586b90ece1d64324841b0116012c3198db70eb21d9c324946303fa585c1dc80311bbe08941a88dff021e08cc40388190b3602246c58d771ae219441b685c70fed02266ef82251cbe37b471886510111206604580491bbe36946c28e3d0e4301549a843b98afa52a21a8c01700261ae46ef834f06a251dc15687210ac620641dc8055140238f42908e2a94034d440888e46820f041c54849fd80aa60e24e0c419011526f60458049246e50f2044c5c701111c86045804b009200c46ef82251ad236a46d28d8d1b32364c6d085790e42171c32780889033022c40c8d808e43043c0888d9528ee368235cc3bf0e421ae4a1f47218e424e5404547218e4236723c8c5831c811c8691b943d0c660efc6ef8e530b36372c2be94b929390f6e2588d5486a71c844e08c6c848f10643c8415d8b020f6c8f4408b937a022c1a9815d1c2a35b46b582471b0e1044842958b2f4235946c54247848e362cc658fe8937b386c0ae461f8af64e6a1a9cdc71bbe015470a803902ba0d441a68e5307a20d4c07b89bb00e21b043da885f05d20aec15e89271b56187c6ec43539c2a371c0ae8e53137a0d4c73149bd9bbe0f442cd86330b6a235c40394bb1b950576729808b1af638546e38dcb1bbe0f4402a803906d208948f681f9240e2be458486670ffa201440187ff0416028c05484c9232e1e84421879b1b8204cc0ae8e111c125c34b9483269377015401c857b0b360f4467b4985810259fa376c1ad07a9022e6ce86ed011525fe087813890ef123ca7848578efa603a076c0ed087d212602a88530d8e2122429c3d3194d21269409192907b21dc424483b86921a9ca4347c1881e1f02059c48f01651f5e0b7816d24dd020e2bf8651006a25fc30f8b0f0e221c2c42a885f10ae1f5c041408986da02243fa461d896a578a17ec40f23d507a627b83888167617401295fc8107214c88d8203104a553c0c195450ca2043c114847900860da449080b305fa17143fc8083130a16544b6408380a2020c3ca40b38d4e0d240ac810f0452010c1b4883d107e20ec418890103d2232c6f080b301ba165431a85bf04d218724b5c47702e200d44b549b58af218dc362947d0bdd1f062e1808124b61f04b3f49b3891e139a4d3c3d129c1264e68281ad130f435494e41d38432074a4c2c893120e02ca103c2072a4525c638b857f12e126068a7916b081e3dea4bfc9fd2e79030e1e58057018504b695d8f87025922de2bd88b692f30e24b1c927892df204c412865117f1167e1b5859e928b1064c1f48b78d024abc48841dd83ba22dc3f48878908b21147c780351d45247e30a826c90c70b7cc09959a842f109cab541cfa26a10240e792c11faa59148b0962d1dfa40cc1df81710b06390483841cf9eee046c204916910c63f54025913525924154c1683d72066456c8b0864f08d2085c3fe8803110e238c48f81cf21e5085e2bf91ec839f073c10b806707d248044bd48639dfa046c2048863128a44d48b0915b07ae60b41c6494590c611dc0b8811b22b613dc8198b0b1326043c03348638812218c052913507ae4582431c471022205c44c990328f2360b44308015002e61a2378c5831b791a0e2c1879082371bc48a5840b222a40cc8a58409290a0124729916912de4584958856f23ae0efc1eb855b0d063f540e6960725aa046c4a246839dfa44d402b803704460db445987fd0f2e1a0c84d80890f2a218c241920b20e11a0e459880311c6394c4bc90f31f96456c341905d129125e604891fa92df52148b490330b06102499383bf12de3f5423b8efd02e225de02088b3288a579c402496f839a394c554496b821e) (q (ReplayFast.packedGroup 6 0x228a0f2c3d703f9054673081e71cb60794724837d1c9a373420d8e17082205446dc812116fa38ccc2e848f1c5a2e8c57c441b83ca39241238b7d1c6505460f28e4906fa39342bf809f0a5214ac29383790822476423c866510aa216c27b90bd0f2e20944718d3b1a56350c700848f25ea5514a188e2d19fa0544553437d8836385c208847306fa395220dc1e51c92091c1fac41b1c6507960f28e17083638cc1fa8e4d08d21134447856d900e4b0c6e643f588320fd220dc52d16f637321face55014a35f46e683bf07ae0e8ea5d8dad1c59079601f83f483b713dc689415189a2076c0f287450a560e8c0a893fb288e4ee21fac41112050e8e296852b07450f1633e83c483cf39840f3841b07ea385c2c283bf1b3e3ffc719841f007e39542b68e4d08e618b22b6c3bf007e4b3c72485851ffe38cc2e6856d1b7213dc5f980b307fe4d1492f894c8adb0efc01f92cf1c9216147ff8e3308f2395401f8681016638b21fac41b077e0fd41eb8e551afa38b4a4a854d90d2134e40394bb1b990fd62128e4d03ce367c2c6841b1cc215b471980810e5e0fd43638e5487eb0efc29685290a56149c26988a5114e46ac47a95db07ea37bc2a685550cf223ca397c47726f236e22b6ce4d0b1a106c73085290a56149c2e6856d06420a143c180271caa5e64363872f17be14241ff83a51aa11cbe2c682fa8837512470b872f1b72106c4548e610b0a1d2c2368fff10e2392450989f9142250ec24795f10c052e8e1e18e54942739842c2841b11521d2c2368e491ffe103429389f90c0e253494b8509176527e6323864513f2284672a83c31c5922a60f38d9e90e3106ca2481e710e239821bec52b0a4e1b1c1e684d320160df2438cd9f1c2e39342c284730e95106e20d8e328e5f512420d81e70cca3982316c52b0a4e18b2332cd9f1c66385c2c284790e95106e0f38e611b3e199420d8e168ccb173472a8a11083e1cbc438846d115239244a684f70cca188c1ff4871883e21c2508c41f29aa21c4454c47908da36e45f98e4890e300fc3408e2d10e2216c4888d7c90e314ac293888b1152113472480b31c9a1b1c1e684d28e9710341f7886d26b11a061e1973d0cfb47c4a4a462d879a19f4b9e44238b0e1d2a0f3c62d03ce1a049ca84232942536429585271c2e14245e48bd117660decad48ba28c5b4e547198e171cc218b423684791c921d367ca8db88c5b18b46f795db10e2222c43988071cc211347248f951b72010c4588dcc8d0310ac30341e7a72a373470b862d1bde398402281e70d0238ccaed8873100e22c2340c2852942108c28580cc83cf0a1429389db013e0a0c0f38e171caa0a143a28527138200b46be83d1197518b69eb827b1cc2177404f862d0d021d3404896d30b9e385c82e8e572d9235f46dc84791b9a4adc72a474d8e9a14b40ed81e70e8a149c509926b1a6d1a069eb862d013e17743a6852d0a52076c0f3874517621a0421191b5174a28449358d34976309ec9eb46818d02145c3034ba58c5a142cc4b43c58b0236c21cec52d0a56015c1e2839c9707102c1f64b7d8a5a2dee166958f10e5032622e92870a1603225bbc87f20b52a5e03f8a9696df55c45a94b4d9f6643ec7da4b25a3de1172590c11b22cd2c6e9ed828696333b5c0528ce2962b24bcb2393989383084488f417980d6082c45c88bb0fba46340bc81e313190f7e4e083de8e87160c3a18232961f009c143913d1c492c06bbd96788ee308d43b8471d8e3a0a1a57bcc2513da316c5309343181d2b9e5ca8a3d172647045ad4ae5a97600dc710487f9e7e10448394089811221fa39bc0890e6d218e0448862873702241cd412d811204b24a4c0891291128604484a0833f02240cf46b781121ada15ac089056918e604486388c83022432044b9811212e218ac0890629059e044816695c30224654422d811208b204cc08901312b6e04499188e5702243954ad9811261c256bc0892f9928ce0448a32925702244954ad581122c62569c08930a12b46044984693f302244fc4acf811262b2566c0891a212b2e044990295930224c5048c78112231a563c0892e052b1604498c2861702241854ac38112564a560c0892f092afe044951695770224c3241238112048a559c08930e5174e04485d28ba302242e84ab1811261b22eac0890ba92abe0448cc495530224b394aa181125db254cc08916412a3e04497c28db7022436d4a8d81125ea2545c0892fd12a2604490d0950f02247e74a8581125e0253fc0892ec129ee044975694ef0224acd4a718112474a537c0892e9929b60448f868cbf022432f40e18112038252ec08923650d76044835c8da702243694a558112541a518c089200128be04494fc945b0224a624a19811251aa4ffc08926c119960448664921b02249c74535811214d21b3c08906cd1da6044890c897702243b441ff811207fa256cb9f097612b455849c187c238a24dec2b9029d26e652785b114992636105933292775d1c829492d841a4db216ac2110c26036416a892e9193388c284850b1137006c5c18da68047540c4dc80228997080cae0402b899616c4015484185c22d1a419d5c728065cd240cc57d31c11ede34486910ae51d9e0d1814b0eb2312c34b8fd88eb3297409b8c408ddf0224247893a8dcf11cc23a8fd88d73010442046818c5a0332326c3bf2a95) (ReplayFast.packedGroup 6 0x125456143af8e72134c34884e309f6064c1d744fb8cc60b7415344e389a61a442ad86630df6138c10c827705ba1caa271c19309a61a441d7c517075d13568c792d689a755040c9c7390325133e142802723cd12deb048b1a88e709842ce913c832711cc9b486fb03260244b3d8a7a832711cc198868d26d21bec0c9918512ba59ec359419388e61a140c986fb01561a2c0e9955114f644f48f3828688e71a3428880ab0d0a1a2c28c872314f64a8c89e887c88cf1ce4c7b40c9819220ea232c0c90fad020e064808283c303240f0445b819217da22cc0c90e31113e064926e889b0324473441b81924ea2206c0c9235d0fd6064889287df0324a0d43ed819225b21e2c0c926d50f0e06488c4876303243f9439d81921e921c5c0c90fc90e1e064874e87070324466437d8192232a194c0c911850bde344869124610bceb1b8b46838b166c37a41b58df657d2095c9af099e083c09588b92bc504ae064812b0d4e05643bb84cf041e1f74418890102ea571c36589c7025e0a2433882c1066a0ccc194828304ee278400d89cb13ba2714c1786eb117a0bda095c9cd02b2133c95492c704e60c5c45c812f1062240441989c6819f20c4480883280bb017406787890daa295436e858b050a009c34291e71531033e02e82e50cbd01769ca86450f120a1402e842b2a260b9416f967880bb09ec9eb864505061e24142812b0eb65e1c01682e5095206d4179837d122e17fc2fe851530d63b5c067805d2e3a064c0e2437d85e606d409582df05ca0a14016978704f60a0c1be8ed725c63d8a1bec4a9050a0df4a89986b1ba605ac320437d89521454c3541c5850a009c19e81c515125afa179c2e5050a0a0c06684090bfe0d0417941b5850a625c215812b050a00b4bc381b527ea0ec428b84e2836b0a1432282e5005a1d6c13d82830f12009c315855d0bf65e4c0da813d1dcd06d60678b4482570a141ae86ad0d5e0c4406686b10dae00b417296f52d1212da092cba913c201ac52840c9824a38b4095837d1c2e06d4064804905230f5c99d412b9afa04ac0648e4d1b9a395436e83d1070e36e41c18e490cc22be420480b329a638cc1488e5a870f06d493b80c8870711bca9f891086fb3934095ce5502560df40b88d7c86fb04ac1be8475008614ac29383cd20460542095c12b06fb06d406494851c2d04ae0958db91f2a06d2148d57910da2e0a095cdb91caa35f41e6857b007204ac1c08855110e0a440da80c90a5214ac6e8844f057e042473342918af600e41c0943510bd04ae2338e48824b35f472a81251c2e15341ce4125824a03242c78e29036904961df81b5009203242c78d7d024a4e548ce917f10ca396c204812b1c6507f6c638bb2836b07f40da83831ca907f60fe8e5b1b3e06d42088af91b9907f606481fd1b720e2c295837d1c9214a41e180c903fa36e41488e010232113c445885b1b3e06d401f83871c9a054472a437d86fa39521e1c1fd019236e40da84671c9a0e1c1c5c2bf28a50e1e36e80c883fb06d41c38e5b0b0203240fe8e490cc2367c29685291caa0e2c71683c31c9a11d41e6874b1c665b84a6884f7247a0e9467e43c3870e396c72a838b1c5a03240fe8e491b3e06d420885810cc20de4295852710ee123c09494d11b5e38cc2168fff1a320efc1d1c5430a8a2a2a1c5cd9f036a00fc1e183c4870f39540fe8e4906fb06d42bd80c91b3e0df47198fff07070f446be437d883e1734aa180252dc107f66cf81b5019211bca998889111621bc42d89131cb607f41be840d1c661734871437d8a6639520fec40907de107c71941b59b3e06d41df8e1703fa512420c83f51cb507f60648e170b1e5b740da41e78e6a1b4cbe841db8e6a181a0dac1b51b3e385c0f381db081210642128e331cb60fbc2b6887283b703242c78db90a5a46740ed962d002e00647268d7d02e213547248661048e5bcca788e33071607f4284947923ba28944db41fd819214b429385251a1e1cd42078e5a83cf03242c78db90a5a149c0f3919d03b658b400b80191c9a35f40b884d51c92198412396f329e2142c1c58a9e83cf03242c7852d0a5214ac2938d070832143c28a8387134a34cc6a795d508ca116c1c541db819235f4b228dcd074639520dace171afa395406492c10812012c2c7939d072a396c71983ed09a621ca0a8c3cd0af60e02095c86f07d90496296852b296903260a88e611b3e03240928e490256385c23c874c825739840a88d9f01920124213838f1b9a39540da812b1b7106d629684771c9a0f5c6be849d1c5904ae0a88d9f019239840928f951c91049623684711c2e1b7c6dc40c99cc20324724844d111e201c6e68e55297635f2064c1511b3e04ac70b8427009214b4294852b0a4e091c430838f0abe03246968d431a7a116423240c98256385c0a88d9f084e012472a838f1cc214b429580c91a5213646e98d2f1c9903262b7842700920e3c97a8b25250e032427d8125043a14d2095ce6103ce396c2bf81511b3e14a46e6804503fa3924095838310aa46ac5c18e330842076a095c1fd1c92102c71984f72a5e15a494b8db91166201442e81b50256102c719952f0ad21024a9041b5881638cc20484f7247e06d40598e4d1e5e35f20fec0450de21132095c1a3039a07446dc8e0b0e2e4784700866d0256259ca9c90bd1a2e102c71941cb8396)))) (q (q (ReplayFast.packedGroup 6 0xc521e4c3c91ed5018603090168b93173c2e4409983d6026241dcc0b2fa21e34322890c90671cd422b48279842279c9758c389047168c4ef481b8b46271a370d85318e1077664381dd0a750d36035972d03c60d32053c0a728c11b5625494108cfb137c164452b8a561b8231cc2d9163918266728f3a8b4b19141ae85a50c550aae16c99210cf9079e0f393030b1a0a0c319899f0c8e191415585f5159628bc9778605970e2edc5d78bad261a2902155c1e72606163443080170c66267c323864506421824a6a93f50b9629543028a7705561f3c26c86bf05b22d1a302c58d05920f843e7849b0c710e6e1cd8fc683cf1634b0a94dd0c0e18140f3881b145e0e340a086b1108245bc1f0460583ce009c2c694dd0c56585453b81412605079e2c6894d2c2a18142e586d503ce00a236ad3872b8a0a040148aaf0daa60f240fc0250122575a3f9c6fb2ef623ba3f2d33d27aa59a437d802516011f6e2c3858322d51f5e2c783ac8fa70564163844e8f835a24c2a40c193c229445d48be501822f9a3d2c03719551e7e4358cb48f1700cc01e8ea28adb15b46568ea100663cb23a7d72917211d360a581932dbd1d2e2c78663099d05ae00b801305b205aa37ac2110de91d169928abb268a5d4c0ff472f87fe281c200472b8a921fe238dc4ed2921022e1b6808a849309245c94179899a05e4ace45fdabf617f238ccea916123b8237ec7790eea2e4a37ac7732c1a1c6a378cc8d169503b621e80ed023e6052372c5ff10c102be05788b2856f0adc33187390d3515360b8847707a6153236fc3d310911b2e1e99192811700cc2bb808a8d67068c1ea46ad8b2a165c22646abaa322442347c05100a60f121d8c3b1103e09aa340c6dd2fa119f61b08fee8b4702a400d455f8abe30ca2abc1ad2cfe003488345498d421b94339876d0652536a21cd4470caa352a214c0451d0d0d9e02180412ae902865968b51138e3ba45a9403b80760d9c09c80a1204d0d9e3e98803284904d601d8135142d0b3e08f82b127b10a6e9be86232a3e0d9a0b3cc5b185a29a49868c62824701248ce8123025b059c0664123809204b409141fba06e3e3c81a900d165640ba091c049264e07ec8ce93950ade475c2ad81672ab607440e68845037e071c0d192210aea2b1c4a497cb059e146c384927b02462afc21c854908520a6a2a4c2f3229d10e61798fc8885311c41799146859f556c0e884d9059e10a4982937d27c221f2214c517039a10a45b79380885331046268cf12cb2315a167cac7039a074416082cf122e5a4a0fdc049233a059c0248429025b07ec0964429883a10a40e881cd009246742b781c72ab6388c5638123129214449ca84390aad048e1608123059e0ab221cd37d157e2dbc87a90c5213a3f5c8b58827229910a60668049233a00a214dd451053642fa1cdc3cb1fa904961eb9303073604948ae83d701490e6e1eb848f0851049609283d7014a0e342ac838f00260eec247902f2c8a0f5c99380a50d5610bc1c68559071e004c1dd848f22be1254ac0801520aa3c4c7b9839b228e10e421b8ad1150e2b3a1cdc2cd10e6201c3ed88b31fb904961eb838d0ab20e3c00983bb091e0294b22915f07ae02941c68559071e004c1dd848f21de0f5c0529055071a15641c780130776123c7e883d7264e029482a838d0ab20e3c00983bb091e1c5c24a80150ab61aac2ee8f731df21f048a38437080a2b441cd84a50a220492042c051010a409a27eca870a490b263409939004e0f841f1924b05921e343228425273a29bc2d184fd0bea60ac57e873b14e22a3417444fd87c2492cc9c83e3059210942a481ef0c8a1e3453783212c2e23cc2d1875b043607ac9ce83bf2f2e2eac44d84fd2dd6535cc6b44fdb26e0f8a164d24b0d020a1c27e82c90a262ca227ec68124960a1c33e84fd0d1d19f634087350cfa181a347c681004e0b4c3c598ff1ba65e1c52e85cf21d91a06ae283e3084a4e1a0a0c60703b61cec0a0467d884a00b220ec049083919e678e8fbb08223f5a332d65f23d119062c183d48707208c1c1462d9a622a8c2648d388bfb052c7ec45f7865e5d022b6c03f00720114739455f8abe15b451145cd8422082c51e459da2b245942388fd28b0b056cae840b9837e02fc05c8e3714d91606391872d097515ee9778a2e8adb04dc52d455f826e2b8a2a6c57912ed14d6363804111664d5c401855311c6223215cd2c10096198c4de82b90a324322299c0f7152e02c2296c52d079e0f34787452da2520f4c770452b8eb61ac457043c99cf23db41e48e808a5330149788a04825704ac4e4452793be272409589da8a1f05c493344fb900615543cf43a1806e0e821dcd0f5201a3d5405a90e6855728c456084910dfa12ea154c41123b5049e14082b30cc60aa417482cf024e027c082810314da2afc906817d00361a3c5a58b55168628dc3bc835f26ee21e2093c2b30552198c71a82b3055209e4093900505d20b3c27d93890772087421692233079049e15982a909f6143c2ad8529024e335c284851707fe57ec0a58f1b168d049e39c95b30a4e198ca4582ab024e554418445298e72144cad985270a320c22293c6fb1b7e0c4a287c2b327a20aa615987390cc61b543c082df055113ee15987390cc62a0c3c086d509f60aa61549747004a24aa27dc2df1505138e16f869889a7) (q (ReplayFast.packedGroup 6 0x88c1149002811306340448f6301120b9463a818d018e02240ed810684a31b9cb8041f5a0623a8c7c7903720661b7c7f941db811220ba0e2d11520b61e9c76c418d84ee0b841738305018f00a439a818c811302240638513031b063401440c78112144c063818d8b16063430182e50d25031e0448425005a1f840448513018d066e28b814a82d3166c30f40c7805a0714172816901120a1c0ed87550eba09c428a82731bb60abc99b979705d607ac0cd91bb018e12a418a835a83b70a1c0ed802d038a17740fa8273062e376c157933705d609440638315078d09ce143826103b6423c01681c520360224204842b0a0e09cc76b968902be02ec1699878862b406c145d8ef2b7e63d4145804c84e75ff4b8941f58a2a02220edc089050e107c8da41c581121454b4b8341301657ec7d94169805a022420482d905be05a40ed83f902be4ffc86e910316063b5482c81c511f9076e289808882d3076c35e82d9004e02240b485170c020c5419d80271cc609c41394169805a0c5c0fa81db02d20b642ee908f067a0d0410d920d2cfa3b5c1e341f583b605a416c808903ea02241e082d90a26057c1fcc51530150f0601682d9168907d6289833d0682086cbd1920c83b7022416f802d09ce0fe40ed871d0781076e16f802d05b22d546198c2114b64c3461a40898112162c2ad8607106e142428b81db0b1a00b43f0855d0aea07d424f80cd005a0a1cb4482612b3e38fc5a282d308b9127e066802d1bae4a5c202845d2d1262dc07241f58112162c30388370a12145c0ed80cd0b1a00b43f0855d0aea15640fa828704c2567c71f845d05a64a5c05d8ed7316e5cba169c2c116160b4a22ec0cd175a0d0cc27873125964adc7af42d38ada20d47d28d01093e08ee2cd80552a2907d62848517029607d422e8b0b1ba6243a0fac0cd11ce34145a541db8112162c014408983b600a43038517117e53744a68837011200b43f0966d161e07d4b3e882717563b5c4c54089906e02aca6e862b2c2a253430393030592137c16983d701120b6411d48378e76181a413c0cd02be62e23f0c2e705c20a04141827706090d965c28ba91c1e2e82110c36504411abe2c692be861b388cb24830c8c4b47441744107820e3bea0e4c51705ce0b947b141c183261e0428b86250fc20c5c19b8339252214647dc8e270d5e14440e081c915922a1458c88268fc318940c997872e11189617382e50952145cbf641b5804e144428c81930f021f8431186450c4a58740da887c8fc356d42bdc5fb0bea15ea3bbc8a707c11b6e76690f307a643c2347d49f005917f637885fc8c3b0acca9d4563994e05c43478e7a89eb3d3403390c4899745ac7bd90372d06453a25ac5fb0bea4bbc55443b7839a46f21dac20d18b2548a171d2c32976459a016c20700590a964448a408543060c375844e840f081c0144273854211ca107c3131a4e2eaa103c7350b160a1410380ab041e423c30186db0d25083e142818c840f0a1415e818c82870ed41db85632a8d00be5a982e5040e2f2c526814317a6056c1078bdd005e4a7a107cbe3149a2f2c0a18bd30d4a081c09b84b10406056c8f9817508921f845ec89052eb614245f24207841e2f8c10382a504e62f9216dc6eb19050a9600d851709e909ce526820d041e2f8c00d814317a61dcc1af884b113a20dc5ee8bcb3082142c5ec8b532e660b6c5b4420f82862f4c52682e30036083c5ee850b0036083c5ee851717ca2f641398677179509ce00d820f17ba2d4c16b8b690a2e2f943b6814317a6293425e93f1120a2284b998bca841f083c5b4883717260b5c5a9420f82862f4c52684bd041e2e4c1528bbf2432212c3ee88311202132a107c8ef17ca1ddc526820f02862f4c0ad833704e612d430e812f0ce20a241608b5291df1ddc526820f02862f4c0ad957b1182214490c8b5317260ccc4778b690c3a09cc7f284b491df2934abd8b531182214490c82d7172513d641b8bdc85c72e4c9868bca828729340a18bdd05c62f8ca0796011725132e0ac84f52e6a24b49fd8f19296d0b8e5e5814317ba130c735820785c62e4a0a1d60117260834103851717ca2f2c5a9814317c6132433b95290d4e0b645b44143840e086c26d8142840f081c1728b52840f2f2c5f18b53003604dc26488ef16d2132c3ee884b040e0b845c948ef85b22d4a41bce6b1796130c526461da75e20dc30e42e385c62d4a473c81b168d233681a8af9222d232e54d8bb6918b2f2c5e785e71759230e13b8b3691532644aca92fa8e8f242c9cf826a82e705cc0f1929285a30b443a38584914f048c1ee48a58d8e0962449c669314e307470280d70886463445d884d2346548c5c844b5896a4fc4950861c911f0dac2bc8e18911745ac8a790370c823dea3c1cb2f167a0c6c59846178f06185a145c2330516553a444cbb513a22e6459a821f176d1d363a6938890f3109c0914641881e19022c2c4b10b090576208815c90e3160c8f445d18072269a2cfc2250b3d026e2e8809a903f005440f43a1808a0e82368c58f0da107de0f581f6813307d404c4021803e00822b8c55d0ae121bead997de90db1674b3146b78d6e2862044c4df01111cce0d18732816b103c05a4077859201da434d3a714650a862b182a090cb13644a144598c6e1162430c56915b1217eb1a943690930d5449b43158c02) (ReplayFast.packedGroup 6 0x3d61b38f8c818f112427940bd8812460c91140898a8a088203bd7f9244253ea02fc0e9043a0ad466b405d892a190a026c7850da900b6044804d0e76079c6fe80f5017a00b4b44807700ba0a0c02f4077811202f407a9689009a1cec18b802d0c8e0a0c14285dd2d5a0d4c03b850706c901de02680890c8e03d4b5680bd2d1204f42b6802d050a18cc03b98b7018d03d605e804d027a15b40448dfd0e7600b413d86450c8e0a0c14286331aca5d8c08382e505be218c53b86d72ea20cf42e583072b0e03d46e9851515921d149fa907f022503d60448107009a1cec17282df017a00b407a4107817a00b427380bd011201346b2901b027a15b46fe873b005a09ec3228647050618cc08382af09d60454183814705d60cb4ac386ff0a460c440d8828b0281051e2e5804d0e764cdc28a850b29aa1c1a08ac0bd005a022414186470c8a013439d810705b2359409e856d1bfa18cc1ae89ff09a61244089ced70281041e174833d15b65b5207ac2850955017604480bd2d1201340168645050a009c63a8b9f096a079cad8404d822602241418647009a0174b5680bd005a326a02fd7011879017602e80bd005a20bc04486450c8e017408a8a8d02260b641728107009a02f4016827b050a009c31985150436142c41d93f5031e06fc160951329422c2c07a843d00be00c40a0ccdf173904ae7d28ce51a0103d648b8b9d01ea20d47d287372d16340208ac11300ba0b641728107009a022405e802d0c8a0a140138633025e07340a281470ada13ac28a821b0a164fd40dd805f0c7a2e7450192cb309e3394c25405f80be2b12089c05d05b20b94083804d011202f40168285004e3b5cb448113028a051c275805f0a2a086c9fa81bb1589044e04480bd022663bc02e82d92d12191432382e51dae2184adf8107009a068c14298f5151a0b041d088b30ffa201440987d523aa04ac28a821b0a162c2c9fa818f022a544c910817b055a0bac93698eb221904ae05e802d105d044e02e80890c8a191c172810715ad0176044804d00ba145405e802d05063d8a02ec0bd005a2d140448283017a00b408982e900ba041c9fa804d050a3b5c0af81151bee19ac959821b0955044e0448283050a0b7c0898b55146e2d0c0bb89c6822b02f4016808904f649ccbe04113817a00b45a24107817a00b40448283009a145c14281b50556041a026c089017a00b4322864705060a140138633009a17fc2fa85fb019a15b408998b7022a0b94182898b0df637d455086431332031a08ac0bd005a2d14089c089009a17ec2fa80bd04f619143238283050a009c0af81130fca1fccb154113822601340448645017a3b5cb44864705ca0b645468ad4822701340448645017a3b5c2fd85f5005a191c1428027274e1c9425c404d811202f4016828505060d4c0a0812f041e067476b95bf2d12057c25488a30e3e602c44d97fb0ada406cc7782e505b20ac41758233301a01343fe812b0ca2465c41282970526002408a81130692520420d80d32c2e02ec2c9928f048106760448283017a00b4bfe8141050a61d40ce420f811202f40168141050a5b2410782832ffa067605e856d005a022414286330339083e044827b200a050405e828302be602c44d82b1083e0c320a0c0bd005a02241428633312e15b40a0815f033b3d54879905121a642cca70414181120a14c4b80bd005a191432382832ffa602c44d8ed72b7e5a24c7a82e505d62b5c273980d30f2406cc77848f0cee264c35c40bd8282173c05e86ae8283050400b88d0828302f40f3808902824e741e086450c8e0a0c10782c905b22a34160819d06410b26c0586f121ed083e05e8141289219f4c9241e781121914323865f05ca2b5a05ec0bd0112191414280270af502f60448283050a05041a9801b0bea0cec00a92dd0bfe4de40f3858d004e191ca24864515960f04a96827b07f20b2425483d7017a16943ad84252c46388c10793cb05125a840be961709e210ac9c58a471472290c50f8a34878f0f1c4ef442b8b46208c1e398a2884b0f0404486450c8e17fc9bc828328920a14013833b07f20b241eb80bd05d22a3439a863887f3022414186470c8a16340a09449078217d41428027159617fc9bc833b002e005496e801b1582079ca9695b309ca0f845bf88c70e4a58fc7be873316990f0639d83c0878f26bc98689d687830c5ca2481410b1a0224141834105ca0b6421288f319ea4fd4a6a835d2f2e1afc0f595df10dd0cee2c686e501110c862128522860b3cac3048f5882575fecaf48f9102f204aa083cc75020d05060a094488557022414281b509d505062c680890c8a191c1418285004e050428b85ff0bea20cc565868f002e2b0415583d70b4a4bbc27242aba592145c013984d154a16745bf4141811210949fa858d050a009c31588f30c8e191453794d50d5e0c84141814107c21a044328a770d7e0b6415585c91bee43dcc3e8b4a8283022421293f50b1a0a14013862b0c8e1914537832107ae593434787cf002e126c56040c79f023ccc6728f408113031c044802d0b1a0cec45f8b2929ba25341828a2f02820b9c36b86b1050e2c3c92183e086770224212802c862b40347669051311e43ca182c08909d200b2169d06f22c21e9c77d4273a0ea40dc8b4988f1e0108a63d39197119e076a0a1c48f0285076e36386ca831b))) (q (ReplayFast.packedGroup 6 0x1d2c642400f805a445c80a81971ebe15b496187fd235607140169117202a065c7af92c30ffa465c00781a921110716885842d2446170c040864107e6480c3a141a9835240120cbc00f2112445480a8ed929761ff48cb824b0bb2065c0e28739049d07160079089202a445476c94bb0ffa465c12585d9032e07442b4855b0ac2622488c822b038a07c47dd41c5a2323b6411e8361038a0d0211ed015222a153488985690e12143454385f92eca4442115c1d1001e42240489889222a08ac80a956b29da59d407b98871f7656942a6910522260ef4151849509f9065e15690d3005a445c88585c3054e102411e85e7032e40540079089222a3b64a5d87fd232e092c2eb82b522260f8cb448b452e16582a15ac00f2112622480a91151db252ec3fe91970496175c39684bb005a445c11e910b0b860a9c2f384090ac207c47dd82b50a2e0334b3a80f7088256941519104856b003c8449889202a445476c94bb0ffa465c12585d70da61a7c1b6802d222e00dc11e86350c6e3b4c8888111010a0ad407b95a509ca125488242b5a02a4454a5d8803108620143ea80371c2603340d183af064a1c9c85682ef05e21192156d0d3005a445c88585c3054e102411e85e7032e40540079089222a3b64a5d87fd232e092c2eb91192e12335415681f11f7617e47699110855b444c1f18c74832f40540169117222a3b64a5d87fd232e092c2b4823d001e42240cb8b6f049e4464156911307c65a2417286c7174d0ab688c9015005a445c76c8197222a12a40f88fbb0bf20b941708029222262ac149895101990a9e80a802d222e445476c94bb0ffa465c125880111ba003c84488150be2496c3849119049f174ca8d424b801e42240d48e5c847b065c01741cb86b2212c4809734838b3b640cb9115202a0af4a5d80290ffa398c8cb81a8832f00b488a800f21124054319828512fa3b640e582eb04f640140e298890c2e3974ada819705fe39148568fbb29761ff4412954f22320af434a4197805a003c8448633202a3b6413d9005038a6224ada8e5d12fa185c04891172216170c01b828521a65c6c21a84090e2e033488c819705661a520e5c633001e422493c8957038b00b488b910b0b8640547af922323ed06a613081c4801f003c0169116801f003c76c414f8ca251a44b7934e803f0e0c136400f83523d7c80a8037001e17142c181cb21a6007c15882bf046642b488c896f0ff9007e00781a91ebe07340239015006e007c2c1814f22324454a5d87fd232e416c6e082c3230a42b465591912221053e00781a91ebe072c86981cd008e405401b85c511621ff44b7814f215906a680a8037003e160c222400f9db23eec00f85c5202a160c709911529761ff440288010ffe204c8cb87b311ba1e6c127824b000e003c13088532226416c6e082650b360b0c701812d0c6606a48698361050e37ac01441a99f76445470990150b06171476c94bb100223743ff879b100a1ecc00f87fd1026093c00388530496416c132859b001e380c0968637232e3704354926d2216021c06d94591ebe200c42181a90d720c8cc188857107a10520d4ce130e1e179c2328421148104b62f585490b65007e096801f1ebe39bc7dd81a9223204b400f82eb047a444490a82d928e908f680a88b31006238c40287d50082160c7e591d509f2434cbe38361055e2d0a0d4c12d05d640542c1948b0cc644547dd804105660a9c82d82c304661ff48cb8dc11db104b617590ad05da434c0968361057a1ce419e412da02a42b40d48fbb0082160c119880111ba007c7af82ed21a60bac0e88361067e1c24c188409025906a600f8f5f05da072c8694165805e168c2f3828113c1007e0d49119013e0bac11e90d305da42b4159948b25ce3eec00b801f0c160594c839774847b446415e8361222a405482d8d6522263b642cd83d32a6106a6175901503523eec11e90ad05624ecc161905b1db249743fe91971b82445211ec1a91f76405483b8e1b21a506a603f9015007a027c17585c50b06177445992590ffa200c13091ab11c60ab486982b5034606940d482c9047a04dc18290ad12f61c2499b423da02a160c2e2803d00fe496415a81a503520b2445987fd2356027c2ee823d215a0c1685e8b0b2216488c38d423da02a22cc3fe8935047a416a164d0151166200c47187fd110e201c40282231c26638c888864f12120444238845309f21fdc3d085650dd21db4351861902ae037c22742b5a02a171403f925904c20ab486988b3100a1efc3ea803d013e160c2ee8d1523aa517407b91110812488c80a88b30ffe1e6c40088dd1006238c2c1801b056a17ac88a964f111a444c0598ed70a02441215ac633050e0ccc19b9570855b22cc40088dd1006210c2c187171afe06b4a169423064d0aae19592e8819f2e5c5b693ef192a5ca4425812f019d00ae60e8a9100562e44582891518390a5e3818a40852754d42d888ca8517103c816414387ae050a138d16922b611c47ea42518afa4cac2a9867e84830f2c5724221ae02094488c84771f75083e7668e930c1639f20f3c27115a506fe8288f3f20e63e6c83688fb20e906ee30a91b0836b3ef42d041b19ed244dc207912e833b51e4349865d0945051e02480ca828303cc408413d806e2c5c6dd4115a9ca2bc2089d0c1213245648b190f10d0640c2083c76309c9) (q (ReplayFast.packedGroup 6 0x2440cc956680bf003c70d80bb029e0a9c38480ab00960b2402f81c30b1e0ae41ca80b51ee23cc47a6803705de3dcc32d94050b363cfa05ac2a70aee0b240e1804b0b1e0e549ce82b9031a0efc05a902921720b8c3fe87ff0f360bbc8a3836f0cb608f449f85b4847b166c83540b5859200cc09782a70aee02ac384805f038619c4025858f072a4b04204823d057209fc1df80b520060c3418880fb05290c4604085c30bda1b3c46c831d104a46ac18394a3205e13b4a15430d806620a43dd87af00e20c1602a8ff2852b400c040803325821024182948f0f7246ac14a94a309da13bca15902e860b400c38a870f2582102402581a3063a0c14439882b060e54748174307823214ba182c6351b9202042e1857729460b3427693992856220481783870b2e37c214ac0f91b92020401991ab29460b34276939928562214817838b00a61c0205ac4090aee0f5418f80b524960afc5a1423d9eaa403487392c307aa170c04087fd23ee16ac8d5876f01f61fc4a5141c3a73a02ac38482a705920f8402f81b30aee012c11e8305072a1064123855b264a006c0e180e1060e1c5c81b915f1ef600dc17187fd104a472c81b90c720ee32ac14a909f05d60b0c2f99189074a1ada183d91b1eaa403487b90ef08d2193c4cb423d8366012c0d1951d14fa08f438b831d206e457c3d290c6847b646c80690f7047a43ba182c88b0e2e3d5487386412019066629285232a3a4e9c4a3941080bf012c21396d9039a156c29285233136504402f8f95274e1d44917819885934e7416481c485df4b0402581210cc254e4a8e42c9a5821024025858f072a0ae4a4282a70aee3b347618e7d1dde3a8c01e83d5016a0c742838cab28563be2153d39d22ce0a9c15ad0f30e2e45a2153d2c10812012c2c7839505725214879914b1eee430c8198583007a0f5405a831d0a0e32aca15915a836743c438b9164829f003c05d8e1b00960f5c15382c90b1e4b04a428395081206cc8a58f771dfa44d402b90330b06053a0d9c00f05924b04204804b0b1e0e5415c94851c3602ec0d982a707ae15dc15a8ee5225e3da485a803320420f540d1831d2a3a32ac89842b5801e386c05d82a700960b242c78395290a1c241df8599056a39f47778ea3280e00f417742b5801e386c05d82a700960b242c7839503661c5c1df812f056a40a42bb87aa85df5014360864b0d250ad60078e1b01760a9c2e1859906d615dc16482b90e120efc0c682bf05690b260078e1b01760a9c0d9871722d215dc1eb9139273a07141df812f0f5640da0d9c2a707ae0efc76690f321be15dc1b58599036643dc8068223006e52ecade87fd0ce624fc29041b38aee012c2c792c1290a0e542048f5521ce06cc80642b58b1e1a5c34d86c10c961fea153d39d21ea0f5c9ce913706d63bfc8b38e59077e0a9c20492c1024640d48b58929044608c4ad195bd0a421c3438986730d861ff4307844c854f0f5c9ce913722ce0efc02582a7229a0e5420c858f02462eb481a916b2b4619dcade42a7a73a459c153857d20690a9e1eb939d226e3bfc02582b502460a9a15ac3d7273a44dc77f804b084e0a9e7bc90350367015c0a7d35107aa04248ef40bb9c36003c0258bfd2c06415447485750ab6157420481b30176109c20c814f22d63de481a914d04620f543fe81a3063a204c8cb882524da427477f82c9059e4314b1c8d890569053e38b90371ef6453c445803d016a068c18e8507252e457c6558a7d218d02ee0078e1b036609545fe804b20aa1024b01855d0aea1564474842708320a9c0a782ef1e6240cc814836d1ab2170c040842f24b6236446f91ab11c60fcc2769297205e193c58685650d82112c167818d09d63a8c4478515017600cc3fa8ff085df003c70d825517fa012c0d988e920aa109c0a7840908320a9cb018575095204bca8689750ffa2004412888711ba17c42aa85bf0b86170412c8e2f22961b0436286c307860df41678895115e42e4273847d0232120c6c4930708a9053e5fe804b11d24154213840908320a9cb01855d0ab615d47bc903522ce453411883d50ffa068c3cb9197104a3bfc0a7909d05920bac17781e5251a44dc241944685df45746c482ee829f171c0a782ef859e4312164d167059209843d390728593375c12f42b5a52e45720d9c04b20aa23a480690f503660ab6204842708323d54c5f90e6836740345fe804b1d9a43cca5d880111ba20143df87fd235600dc47490f521ee381c82a84092c0615742ba812f084e10641dc8f5521ce141c32088290102528c8f59297040a43bc277864f036650143f3859708b10a9e8b58f7b229e62fc81b425597fa0954766900d3236414487986db006e508212ac04b072615d41c78bfd04aa0a9c17288672d2e0534b738b9f096612b2153cbfd00960e3c1c9857504aa0a9c15691cb18ea2664925851516220524a368932855b012c156838e854f2ff4025838f072615d412a842708320a9c156c51318e90a9e0168409054e0ab45ce82b50d8e16c426542b5a2d240cc4ba9166855b1314264867720ea40dc7208f00854f2f3c26284c915290956204802d22ca40c48b091630e2e5acc3fe8801232e23742f8966b0b86426416985672291093e2bc94332d65092e2bb9034847b11a412a422b8b8a25ba0e2ceff300e3b320d4d09b213e1b1c84c4197ab6a) (ReplayFast.packedGroup 6 0x16601683bf1e6201647af858f016a3c740578f75056e3d34087804108d63dcc3308739057a1a6a02ccf791e623ddc2be80b51e3a46040578f751b363d5411888050f6639f402c81712b72189c0d581a70ac502d60578f751ebe386c05d805f009600b405583bf1ef203542c792c108123cc42c18231100223742f8966b0aa2170c7a38f71013a3ddca0386c1057e02d40cd84871a7d03567bd805f1ebe00b47bc857f015e3dd479882311006238c4ad8f7310ce0ac47a6865111ca3dda057c0af1ebe035405d83d71c3602ac084c58f00960afc36e814b09421a5c87c82f881ab3d7c78e80af0b1e3ddc73e8f3101aa3da402b83ad1e9a043c08440d59e623d7c78e80af1cfa3ddc148801710ee3dcc088810900aa3cfa057cf311eee0b3c7bd825103ca3dcc327836f0b0e3d7c7a68119015e3c7470d80bb00be00b47aa83d71ef208c412c8e7d1ed21ff4362803700ae569412085210f2e2b7c6559027041618d4a23818905e2035430841e59ef6161c7af84471eee09440578f1d03ca00b47b48f79046239f42cc87fd100a1ffc01b95a5059e1e5c3d9879b0b6e5f8c7a642cf9ef63ddc1288f5f015e0b3c78e4251877e02ec78e88b30ffa221c7af85871006238c1a78f730446091ca248f711ef20db42e18761091e3cfc230859b26a63d32057cf7b015e11c47b982ed005a3de2057cf7b230208d43ff879b0ffa1e5c2be82511ed256f4a79802d1ef239f4057857d12ee5694a23879d02de502406c9317113d09467bd85351eea3d7c8c082351006238c3fe88870afa04bc1eb8251069e30cc7b998f90581094629a8f751ebe0f5c1cb9181046a200c47187fd110e15f41a78f73091e39f467d836112ee09441da8cb885db3d7c8c082350ffa15f411182471ee20db42e18f3f0b36259433a87f882133d7c8c082350ffe1e6c40088dd1006210c40287b30ffa15f42c78041005a1b741d68f791e9a04240398927026e05bc0b6832b1ee60c94a3c8f550e121ae40c6832705da4f3c40c8f3e865720946cd83070e02062406a83c48213163c1d68f4d005a3de42be9181077e1d8499d838d002e102443b8f730cb610647b891eb0b525012004cf5f2302163c004810f1e9a01641d68f7480b339f47bb8235240a214a020ce7d00b201040b88f7480b30424a2240419ebe46042c78f77046a1ff43cb88870dba0eb47a6804109da0fa47b994790a12143427281250906511c7b440419ebe163c7bb83ad1e9a00b47bc86dd230208d43fe88870afa51140b68a750406201c11180411ee20db42e18059002e5bcc7b994390cb6120c3fb84e70b320f5c7b4405986da3ddc1118d9b05223da402b95a500b248741e24041865a46047bb83e5021208d43fe879700820caa196c111021e3dcc5858f4c86573d7c7bb8109288a39f4a2381711ed23dd406ec4190249010624180dd008239f2084c57d1eed0376084811129e23dca020c04104661ffc3cd84831ebe163c11188250f2e366c53a94450406056c0b88f750dba0eb486b8f7709ce3d347b983bf07ae0c1c1b78f6903061e74a7980dd31290c960b88f75057a1b74368432381524dd2190c34b07610c761df92a501760e6c7494311a00a426a0abc379017505560aa81570f410c3665d8c73197e03f453c40af8af2193c1b78223297617e405787fd0bbe5812177c46b08d23f62164c9871f650a5614a8ee31d1e11dc76e42ad8e2e10d2153d8ef08f263d214ac6e70765097e20483d304be049413fc1b1048e2c6212fc409156a091c0529158849f0e3c007423d99e6081e20c914c83af0efc07b8af91d4656147f941c3840e2bbc00783bf01ee618c90f83eb10fd06662c7814b0e9a2574b68825e82c709a477f414f8abe3eca015cc750055053601c83808293290409b801a828b58b4014411f8efa1bf45ca40d1801e386c05d805f005a0344067411d80960f5c0a4951d06e21392068cf1f009600a4017811d025e052428b814d01a20b9417082d9183a2c9c53980fd02b21d3a08ecf1f005e0dcc055804b025e009408f811d2516053c17282e105b205145c08775003600bc8ba8b7502c6144c2848aff03321ccc4e681d71395066616a8749171d058e31d80d114e657bc593414f825e637459f814b0a2e034451b95ef16a1033e01683bf1d9a43d480690f3006e053c0b180b521ee15fc8288be704663904c8d86c70ffa0f5c3cb86f121be339490582d905c2120c0674163a1ea43cc2bb8ecd077e04bc806816321e20f5c16790df21520dac2cc94bb0f5606643fe86511c06421a0ccc5991d9a00dc87a857729761eac3fe86510f2e50143ce82ad2dc6439a0b1d00d077e3b3487a814f21e600dc2548577009606649ab991b25820afc289886726ca058c93a8e4120a106662cd9050831b15dc8db8434829f43cc766900d006e1b041df942120a102d615f869680bf02ec70d800f029e017c9ce9163054e012c81a80b5229a0e54123858f22ba45ac234864f0d8e093a05ad39d206a458c87a82a70e1202ac02583e5016a42740c68f79084e07340cc80cc831b15f49ce91ed031a1ff48b588130572526c86240b587ca0a9c9ce90350afa458c87a8709015602d47bc803d031a45ac96082b9081243141ea831d19560bbc8ae418d8afa47b43ff879b007a39641df87130e1a1b1c9ab86ad0b7102d60258427039a))))) (q (q (q (ReplayFast.packedGroup 6 0x21141bb8ce5100a41ac757885d2af2003c2138146808700440cd812d200a004409f83bf017618cc01680d5033600148f6880111ba0bf440287bf001e00f49be8fc91dde0194290912f024a102402190e7035a0462032c8172291010e0fb82850c66049420491f70bde16f438495af012900460cd802d01aa4df414286330086001413d8ea30066021c08b800f00220efc37c83d320620494204810d205202042e1806503ee065c46c85e90e120a6c04acc990286025424b850515122acc2a2851e832f049420491ab07e210bc0a196651fe640bc17f80550e02400a032c19b021a40a42e18043000a02041b68ea300220f4c818802d0df2045c00781250812021c70d8f8f062e00cc13d80d50c663fec8f587cb0d9e089c46c806501f6069409a88132356594c59b926d07e60fc4085810f27d220fc90b410d80221be408b800f1d460f4c06e90308023021c08b8e1b1f1e003c02180051d4600cc13d802d01aa18cc0089881040e091c467902f06de04448028ffb060a594a008c0871c363e3c02180051d4600cc13d819b005a03543198207119e235c46991ab11ba47a47fd90051fe640a4112805529f22024a13928306da02042e183f1002203ec07c81590c360434190411780863a8c002802d0c66515c12c4087808600147518033033600b4319811728ae021a08bd00d008600140ea8f8f035a00b4751803303360354319800f022e1be41e99031024a102433286cf1ff662948144117801e4034021800503aa3e3c0168ea3006637240cd80d50c66081c46788d311ba065c38487150e2e1c3c81b858f1fe608942cd805529f2202494181e501f603e481886dd0c3a51e43499003205e192c1b781170ff216fc3e94197a01a010c00281d51f1e06b40168ea3006609ec0cd80d50c6617bc2f598810b8a091c7fd81fb128a163c3eb81972a810756806802d008609ec002819b0c660754204945730c6620496080bb009640dc1df81f511a62374a1685c51ff6472c4a241f5805a035412541d5805a066c06a863303aa02ec02f83bf046217ba0eac043000a3a8c019819b0c66021e1e889250aa24422021c04303e23e3a021cea3025e07d4007804306d2075404f802d01aa18cc7f9822500aa53e440494271c224a0c2e8815904c2116c46a8363200a04343d080871ff507d62139485024607d212cc5d11fe5092e31982068463236c3cd82079c223fca0eac3bf256256fa0cdc02d206a066c118800f0afa00b43198eff006e09641df95a1017604947eb84090496001413d823520e61ff43ff859b00aa465c3cd93bf0b66075424680fb01f20fbc9a8820683ab00b403581d519e64274802914c8233000c0358118849700b41188259077e02ec7eb819b1dfe092c8394259805a3bfc01b857d005a18cc11a87ff0f363844839419b805a458c0cd8efe819f017c067419b805a0f4c01b8633033508c6016823107a23bfa118c02d20e60114118424b84960f44128c879001d092e01a82318c6633920f2c3d302e24a0a0c4c12520dd04b6319813f001e06ac02f812d031106ae00292c30ffe1e6c40088dd0ffa1e5c2c1803d031a17bc2f58efd0812073c08d85510b8a015c1cf96e32135062600292c30ffe1e6c2c186331faa38447cd412d800a4b0c3ff879b100a160c09f800f007a18cc09685b51c2216e4c1385510aa647dc204840f024a41ac837824708a241b2096c00525861ff43cb813f001e0a0c016827b0c66394477e90710f2205c48b081890c921e345488e0507ae44d4a39861b025906263c8817122c2394400292c3100223742c1813f001e09ec319860d0c4604b489a81cf07ae47a48f58b9b20762cca096c98901f21e440b6816f2586200446e87fd232e1e5c2c1803d06d651cc6da812d081e4eac0868e9c827f0de413d8633000a04fc20891f7210a170c2e298eb200a05ea09fc189005a459c77f83d1027e3f5c0028b0915f2248c23a8409245a02cc8b1413f827e00120c4c18906f200140d583bf2d121c7cc7741ab825e00b40d3d08522ce3bfc12190728313001401e802d0c66062484291670337339483941898ce20de40168591077e5a2476b81892b6a0b9431194cd2a6d0626338802d1c363c7c142802709d6139c378878d0562123c90d8648827f1624016863323da42143ff91670eae44da096d1eb23d240ea08cd54d220d03562be824a816b04b43fc40598b861714188914a808324942a88df2801b0f349204005800a3cc42c4800d06f239f4ae98e411e7d003600283790ada3cc4006802d1ef201047bd82370ffa201442e8e7d005a3de40028f310b12088c1bc856d06d23ddcae98f3f256e387c672859b299101067bb8671005a3de40028f310b120de42b6800d046639f4ae98f3f27062c2457c82431ed213242049223025e3dd405988f6801b001473e803906f2574c7bb8f3128423cfa002c0af1eea02d478e800502e239f2002c0af1eea00247bd80050d8e3dda002c02d1ef202d478e80091ef63cc445988050faa02bc7ba8477027e043c7a680050346003440188e311561ff48d584231ee63d7c2a78709048e3dc42308b0b090613b426b94a30a6e0c0a004cf31016a3c747bb8059001200b47bc8f5f016a3c748c080af1eea08d402087fd100a11ac8d587b3267658b47b98e7d002e102420c83d3194e5bcc7b880070fbd) (q (ReplayFast.packedGroup 6 0x63245c692f5172102d62ef872a80730a1401785ad0b6202d404a834504f203dc01680290ce202e481a8ff30c6a00e400087d1147e1eb43d884d9232e29145238dc10d4a4fc40e59529120a23fc0ec88a124720ca4b99865504d61c3c2e082f50cae1bca01cc671012a03dc10681af2a521a9c04885bb006200e48108291001d02e6142802f0b6202542d385ad01ee088c01b8e7b046a0fac493820d0ffa201c839800b2a521a843fb8e030b864114802906a816b025407b906f07d640c201ac279050a00bc07b8b3b149e307430a820d192a2de44258577112a00d477d95c50052232c338906f206214544dd83eb02c25fdc2404035850a00bc5278c95109e220c425889d0fba09e459d8615041a2de42bb8c1d01ee02d45b58159125a52dc01a80c31e7a4c545e08bd501d2335c26c8ba72fee0f44bff80bf049d02d616c8b54812b0254140802d00523a8c13c9485015b001477f80f7007a4b0c3fe880510261efc4148eef200a3ae42e2869d224601fc20482eb015a4b040d19489041d02561408095001e00b40148eff057e3a8c749908515f22c24002922b08de040c082822d1df1025604a802905d25154b7e83e31935025616c8094815700b477f4095812a2d140148d6507c502561408095005202ac05a8eaf005a3bfc77e800f1d460114842942115f20014360840924561a5c9c480930172049c992827904b62e24b1540b5801e0b0c07b8039016a41c402a80710f5a465c9df854b01ee0fac81940b5807202ac16180f701223fcc0169073210a00148ff8f9b017257ea04ac00f058603dc0af8ecd21e600e4828809196b23702046c71704d1021e142802e809f03dc0274083805a115a03ccb91172a560c5c540658cee252cb9a8b6680b35bfc23684791fa1014e029810b0f29010e81b8ea31f1e400c23c8082803f40d4bd9916a802309ec016801122ce40cc2c18e510c660a0c02c8efd20e200dc02a925d0ffa200446e801f2296401484d85c510e2010c48e896304922cc40c3821301ae4d049e393c5116a0574b29839d00be042c7ea404380861c2402cc011005a18cc13d916720663bf401b80590869010e1418011005a0a14319827b22ce40cc2c18efd20e200dc92e880111ba007c8a590052136171443884350086493ca8f876b1722276c59c8a4b04c601ac4e0809f0259010e008914b200a426c14280431722276c59c8bbd18121dcc82b826529cd010e204802d0022459c4be878d0c921e8c5589677002a142cbc596a3233a0ad200fc02d0022459c31983e5164247aa008c27b0022066c3198065027e003c00f80bb00be0efc0d5401f8022019409f800f033618cc03c8409003e3a4c2908fc7024a02347e9401f80ca00140cd8079081218cc01680d5002204fc8f6880111ba0bf43ff879b0ffa204c007803d010e10d402194592a920d1c37580911dde091c77c836f0222594c06f80a5077e38442da85b90b2a165c3b6801e8123066c0328005002204fc01680d523da1ff44098079008651641a39549010e10243ff879b1002237400782230c66148404883d3012a04940c48ab50b36099412380b506de456204ac3bf00ca1024008813f005a09fc007409180220194096819a808710240088065027e003c021819b0c663ae4290908d024a4264046c3d30259021e03280050336004409f802d01aa010c8f687ff0f36003c31985510b8a16d475c83bf0a42097a03cc01100ca001409f802d01aa010c8f687ff0f36200446e800f033618cc8fb91e900f2154475c85b50a420f4c84680dd213101960488087001e01940218011033600b406a82850c66257c40288010ffe217446e879b0d6a0ea404684092a26045ca00847508de0254897914910ee451a04ac065010e003c008895f100a2174142802d01aa0244319819b1002237435a8043011a045c02284092a2602542e284350e121ffc3cd85b90d82546c04984030f46547c3c7810c822f102406681a32a26003c76b83d12d120dec43b95eb1df10436007809f021a0efc2759688821b257c402885d280211d44494095801e424c75c817b2dc205342379096811b257c40088dd01190246043800f0c66066c008895f1002237435a87ff0f36201442e804500ca010c01680d512fa4df4142809108120334a89956b31364f847d98fa71f92171404996e1086a1e8cc7a8e931fa21c2438a870f0eaa1e343c4878f1c223a9c70e87830b2e3f4c86d931b23c50246007801112be200446e819b0c66023657c887102f5021ea42806480f347ac438909280cb07c40328011050a01e410b956b3046003a03cc84500ca010c008819b005a03543198f1f06ee2014400885d11ba01e4007837f16121ad4204808701261e8c3c6851b09ee04aa043c00f1a063fa48a740798336004442283770ffe1e6c3fe8813005a03541428633083a109c43c814719ca16d42dc818d00f202342a885970352646c0e287170eda06cc387824d2c2e3f640b890db1485019602183bf2562066c0bd85c50022003c022819b050a18ccc77817b055a51940af84092ad5010e021802d311256d44be8e5d0ed2546c0218e5d005a0a1404883b700ca156c8028011033621141bb880510ba021c0a3800f31ea63bc1e8922923b1021e2048087001e63d48ec98ee810f0efc7144065808602448028285076e00440cd82850c66) (ReplayFast.packedGroup 6 0x98410d93e5269651e404383bf00620de436c867100122c840d894ff310203541b595a50f564aac9d5406f8dba01ba043c6dd2c5a163c25483790ce21a5c3498edb00de13642858a451476291c0488a4880df467400c8123024a4b046b2983500dd01c6520858f0dba1a4c34b80711db6546ca3c8bad233a006400a8123024a12a496083790ce22fec25298f7306a1d8c037850b0436150c20296db151e10fc0be860d010e082c04a8d1b1a3a327c685876d05b65e9c06c8cc107da0b5c64540958416056c04a8ca11946329439f81e0812b0d1c0488d0d1a3e03643528d212f4e1db422740918892246c448847a810f283c5068a0913ee282c3b6837480e3163c36e934b175a58b425492c106f219c400d85250a46136452081370406120444b87e317f600a4b1c8fb329d63472037c58f28f2546c083406d86f2033a032c6770d4a12bc48c40518afa15dc809404d89520d6a01cc14b029d00d6008802e805312c493f400b8a2e07042754001805200d40058ea300021b0401680f7005240cc36e8ff301aa40c402a859b07a633da01ac00b1d4600cc05c4001801640cc043802d1fe6166c7518055044a40d413c80510502035431b8635005219c46e4800101ee25845ca8a3d12c616c45c28035170e075c00783851716550426490032062470c1eb9199021223fc422882d00e2024403695d8806b2e144b18a3d00163a8c7f98055044a19c401690351b92021c07b84092ada049c80191c3006a4b044228f8f00e205c43d691990ff223fc32c8328806b002c7518ff300aa00b407b800f03860d8ca748103020a49dc116948c80032474016800b206a3a8c01a80870efa0a1407b802904f240cc7f98055009a1c242f38a4f052e26e45258039000228fc037821d09521ec41f1805f271a1ef4a8d858f1f1e096c8eb96a8809b00d4525800b2066021c3be8a4f14a2013401c403580ca02540059033010e1df401a803909521324ae28bce806b0d5401a804d17cd02560058ff320663a8c1aa80f7015a00d44dd8171012902b6016800b206a021c2f390330aee3fcc751877d01ee00e42d881712b0a025602f8f8e80cb021c64a884f117a212c4808029041a02543848bdf0d2e2f24ad982d900c902560148671010e1df41a2800b005a0a1481a9033192a18d44258847106202b405f806d012a10249268bdf16ce049c0d796d517a102fe005802d206a09e40288ea31fe60154819859b044a15dc014828501ee1fe43d68b0728f601c405cc00524ee2112056cc95109e220c1b5836d135640841da84310b62268c4d083a513350256005802d206a021c13c8051192a212c4188ff3108e40cc31a85771d461df41a2806d1b82203446e85f080db056435483290cb20b2a028c5c30b8a40a48028ffa809f194c32b8328801709e400580ad010e0144140802905ca013c04a8efd0c4216c40078b95079a00d2027c0510502002c0278583015a00a493b884504661ff441282b305ca0414081809f01ee02e406190711faa430c02a810f00da05c48b08621001e3b5c377915b08de0c1c53a8bcd2f8e2e2a05cc0510502002c0278583015a00a493b8845046620143d9867105ca00b407b8001131241c47cd8171170a02e45d3405180160b841df80df012a03dc005804f0b0600dc11988050f6600044c49071124e01441cb80ad005a021c01482e50ce249dc7cd8171017e02e401a40df877e013c2c180f70e0a0252005c029001641c477e8055015a47fc7ea8671108a013c2c1808701ee08cc4c4806d0ffa05c48cb828122c21b74a2a8b550586064411f400b815a021c0058095077e16c431096890dba2d52005c0ad009e0414081808723fe21142c1822301ee03a47cd80df0216419c11989270ffa2014403800b104a1ecc000817120de1b743778b5520da169c08690490cb60c1c70187f705d625a4822410d824e54ea085c0f72b4903a602a80ad23fe211407b80df012201c416187b511ae3b44140944a81bf02b41df80c387a21884007404f815a00b402781f11fad013e0168eff006e459c2be8233100a1ecc07b804f22c605c41e98000809f00b477f91670afa03dc61380ad0186003c1e8804e818701241488028815b0014016808701ee030c00780df015a3bfc8b395a10b5e0f4c8b18125081208f2056c0ad000a03dc2c180e90372068c1b080290e725d72074c0c301be003c20483bf0289037e05680c31c36003c002878b005a03dc04a82e3100a1ecc3df80710002001c02a80b108122bcc0c481711f35030e0568005005a03dc2c480c301be3bfc57c8485161239ec89b8e1b06f2488c2048fd702e2248c059924081bf030c842800481870de40568005005a058cb4484111aca386c15391da815b001405683790186129406f98f50c16057a06fc005015a00b406184a5003642141ec40c3815a0de4002802d025e00a433880c32d12069a061c12f015a001401686710e3e0efc0d340ad800a00b40148281001e09e405682e3100a1efc2c7878b0186012c15c92c1057e0e540cc84090a65030e014800f000a00b41408279015a0b8c40287bf0f1603dc252801b07b2160c41480df07d60efcb1684190186182c87340dfa0a2182c7cd40dd8cf211e4b5840c381ee3e3c7eb95631f91022e112808a817f2e545988b850c2a09b440e8821113a22f444192f72afa))) (q (ReplayFast.packedGroup 6 0x105c9da85770a61024608c85130a12290453282ad25a64d22047c19300360a0c346819302961a1434582c3099e11cc0a1860d0ebe1cd415b8671026e080c04780c3019e03dc1a580e302e6048c29d877b117222d42a093b5113a225443d88ad06f20e5c23f8433088e0f9468180ad0a1a02448e782d102a6129c0934173819e144c28480ad1c860b24048408f84060adc09b82830d0a1a2c161847302861a340b985130a120b3c06b817d189e30fc0c280a925a2023a0bec68d0d161a14161814308e6144c15b81370a120b3c26781df01ae0d2c101875f0e461ce40c9867102fa311414f822d01fd0a7e0c28203026e1f1c3e1889d112a21ec456839d08fe4e641688153088e0e5c2538c4282fb1d2415687c30f8a48e43f49263011e09140be81830626306a0efcc5318921d2463441738d0a1a2c16184cf005e1a2c34282c302861a3415b8283032611cc30687390ce21b041738203026e1c2414f877b204a18fc0b981df0a824d9c0548e8b0aa235d214fc20318a22fdc6158d53053e211c582429fa47221ec44c88ad24c64e6412283971c460c3c49d8c671ace0b4463042838d0a1a2c16184cf02860adc34681930e120a7c16584c315d631ac628812305ce138c6158c1102b20a0a165c68d146d0a7e342868b0586133c0a1868d0326144c28482cb143604645348a5f14820a7c53242cf97ea2fc43a48bee8597064c00d82b709621a1434582c3099e1a3428484a90ebe04dc16782db0596044216dc68b0d0a050c3468b48859f144c3468b4685970ab43a487c318be31a443d98f12b950b261f38fc885871c8c53d42b98f9214fa14fc29f05590ade3468b4a83bb130c0ee42ad840a0c8a08fc633023d0aae0e69606854b00dc9d54085806e021214dcae702150a5e18b88c883bb08240ee4291877e2c62143c71113690a16016981e85070b549fe41e18eda0782140c583258613ec97c427fad46003c1e8921e84f71354b8b4279819a098a136caf9291909ae94292d684c708b40024235846a2eda0efcfc503be4f0a02cc059001d093e36e82bf0d2e052c3a6895d2899066627b8bf31cca15a42499543268a2b346eb407780ee0b24680883531ca305a03bcbad00ee48ac60b8a4500d606620d4c1a90d1a03cc0e384e4835306a40e3c517019906a634680f3154a39b434482bf005a5a24007903115f25c7ca6896aa81e700b40e3868d1cda033428b82e101e6093c91f81a92d120f8c63a96ab196d06a606681c71cda145c00882e1105e1ddcba58495158e06a42c0424f8a220332079c0cd0a22071c16c80cd05c2145c736868d04b6027c079882f2b3e093cb44877e81e7071c3448691019a050c17083a507be00442c08499158e03cc09640f588520e8407a425f892a5a22127d68907c60c3463a8e6b049d0966862915d206a42745b090f4838f071c12c83af0199096619880cc8073305c01c41c78022096c066814d039a145c0c99485038e1444b7982590db2488412f826303ad09965a8942f1659098e28b802d2c4a0e9463a884100165aaa12fc2f316922d4401782ab0221096e0e880cc84b3064c9c44043808640d2000c0010a4d093e000852880170004005424d80025622125c001076d09260008994847f00041e3408980020222013c0270f6d08f600082a481db009c07642358002208a118c0011035030600080c0845b000447340a1800202820cfc027033d089e0008af6843b000458741fd800207f210bc02705ed081e000834283f700041a941f78002085a0fac001088507ce000839083cb000471241d9804e60520ebc0012cd9075600086688387000435d41c1800227920d9c0012cad06ae00088688353000460941a7804e4dc20cec0272335066e0138aca833300044e14197800242ca0c8c001316d0636000956483130004c63417b8002628a0b5c001122d059600098a682c700049324161804e2a820aec001137d053e000955a829b0004a894149804e4b620a3c0272589051600091748287009c918413f804e462a065c0010195033600080cc825b0004143412b800227b2093c00113dd048e00089f2823300044d8411780022752089c00113c1044600089c6821b00044d7410b80022732084c00113bd041e00089c8820b00044e54103804e15ca07bc00113c503a600089d281cf00044e740df8002285206cc00113f503560008a0c819f00044f540c3800227d205fc00113b102e600089d6815b00044f4409580022742048c00113e1009e0008026810f2384c18406f82922eb2018ca9d157a0f6c6a6401988122fec2c79479001200b49a5919d0d2e546cbda803100322ad48b0903102264c9494c823504c21ff48cb82d280331a5c2c786930032467400a801300120beca8d92c104ba1a5c17097b500220004143966d04c20ef418a819d306a1a1a00ccf6f1db6148a004c58f2c5a01bc29284df0a862a3c9a5951b0d2e151426c852300e2467400c8015005a048c004963904ba021c9928403087605ac0ff408790be07cc6df934b01ce595c2d18004801358b4037852509be546c29181250b1e0024c22957310bd00262c7962d00de149426f86930d2e148c038802d024604941bc8f83067e0a0c00485a302ca309a037c01100de150c2c7962d09be1a4c8ce80152a36048c960850b080a049401680710d2e2fecc7b843f0baa) (q (ReplayFast.packedGroup 6 0x1cb4047817d009e102420c801d0d2200fc02883f7042e009c0b08a5d09c2263c76b985480a31cd40be804f08421064577803f0a1a1024047870925fa15b463a80512062458c043909880a305f401f808f09d500fe39a872d0e46013c210801d083200fc52e83dc807f0efc2048709004e16f4002800f007e2be463f9034803b013c047938916261064286840902fa06d40e181d30b0200741dd849500a2060a00ec72d0e46013c286808f271206d40e1801d083210240be80f109c2263c3e0401d880e007453f41d3886e47f4a9b41c3809e10641f181b5011e05f40e181dd2f0616020e1c739009e143420c8519084205f4391873504ee0f8c04781c31aae4bf20e1c4a9011e4e24184988b09fd06d60278419081205f404783dd09d60f7476b818398ea6152027c17f0a220334027405184be1932027c17f005e1444131402f82fe14440668709011e1cd439c872d0e4605f40bf84f70a221a44017801b03860f640028207046a07f4260983b009e014476b800f082209b2028c73900360014103808f046a130401a87750e6a19c41bc8541041e0a440d68137209e4034879805103f1013e3848a5d024a009c00785bd08224be4a46402f98de58e4960812f0ce225e401a800531c6003c2b68207046a07f40178775098222e445a889508fe2bbc12c8411012a2dcc92883470c6a16c42d3804f15f24a247fd417f83060afc0da817d03061474233817e836b06a40c1c08f27120e240be87390e6a023c9929221080a49ec00a802530c25b8497381830aea1474002856d001e2574ad9825903a6104462341838e724c94202922107fe05f4396808f0a3a1a64486895d0c5e074c052417d8a26071c2898509071205f40c1840105c2075a008c011036908fe0088292847b004446242398022232a113c0110479030600880c082cf00440b340a18022028210ec011096d0816008829a840700445b741f3802208720f2c0111371078e008880a83c3004467841df802207920ebc01103ad077600885a0839300444244145802205120e0c011155506de0088792832700445344189802231f20c3c0111a45060e04b817f85c205e20bec5170e6a1cb42848513011e05f41279389080a4d1400a81792bf6618433c884082fb492c8dd81ef02f300441c481d71c8607920b9c05510a5055611185990aee52ec29094c70ff9054e38b90f282931164423402f8022006c017909503f904fe09f85db0205042e08981050636042a0a1c5b109a248ca09cc1ad0faa1efcc66813880e708e4039412d8d8e199a093c77d2931048e3b686a50b0a07842459397113218d436440f78c2a035c1a582132b8609acb408ee904f622d4460806300d248e4931890b0b8a01fc091818701ee54f2091c3f5073a37040aa880e81ef035c07b410780aa01ca07bc18302fe1d1a039c5c500fe00cc03987990f5a1ec440987f909ba0a3c13340cf884e0012052c0110259020e2d8877509a2020c478890726e626a2041c7cd0fc626340f192e080ef01dc1aa802d034604340098317063e0c640888113020a17dc37d81090ef2020c11f86bd2b91020e084810d020e0004734867119a901de0d180298b4610240614013806a006c09b840903f600a4009877d25e6564442780750962130c3f781b70322168c0c4807725ea02e2014c01b026e07ec041810b02f607740db8b910fd61fb43ee918d00522e340528b952d964c62052c08f09b63ee2041c01b026e1df49799591109e130c3f781b72e4a168c0c48509017d01de00d813703f6004c979884f0fde06dc2d180e904fa044a009c409019a00b40bd956d1eb6386c792400d85ca0efc047878100ee033c041800d071e02947dc8e270026005c74a8ac10a561d4a006c00d01070efc0e4814b00ee020c28680f7011e1e047dc8e2715925e7207bc781005a023c28683bf0392052c067807701063ee471384271d2a2b24436400d8106290401c825b00ee00b4007800d2d45033e03b8083077e072401c808f019e144c1c78a4104b64a440098e0d201e0f22067c3bf0392052c01c808f0a26290412d8005044202a4513407781060efc0e4803900ee1424289814b09b612a418b8a4104b6033c8c38a2101523c72067ca4103f60d5c425889d022a28a45138a2b2e660b7c50e40c3819a0012041c083077e072406780c305ca0334035814b24ae3a5c73884c703e5030e06780c300d6144c77d84c71791020e1df8082819f01dc17283bf0392144c13c40c380720c5c26692a900d6004417282df185a4ca460640838392006a03bc2e5095200e418b8b5105ce5fca01cc08f0f0200b417382e505be4eecb8483730df64a4425480391a8a0524c2f8ae91cd633ba01cc08f005a33ac04182e7011e00b4b8486fb03920b9403b80390a2610241b992910952033c958841901860ee2067c2e5011e00b403b851305ce5c2437d81c900720dcc94884a905be089c0a59825018715ac6a9877b038239ac0bc8a5880ef023c0e48781050a0b94047802d06e64a440e4814b2e121bdc37d878127760b7c1738dd301861514b87874500ed030e26d85090d82144c09280a5164a407a048c7590035023e04787390d1a064c0a58fb303261a34afd408f85061a1434582c3099e11cc0a1860d0d1a064c360808f143604645348a5314be081406b809114ce1dec7948973285e) (ReplayFast.packedGroup 6 0x299204ac6a5095e583a03ac075077e044403980a1085e4bd4c978b55015a030caf68a6114c602549e940c380e601d4050992f015a0034c018b550d2e4bd421781a3077e04441aa816700d231549fb84c915f6014481b8a0120e901a6108835f1096240444e87dd097a056c9809323035e0ed4a04972900ae01a42d3839f09124752056c07300ea0284c978b5525ea00345358c65261a3172050cb490222028401a82d5168d028628a807280eb01d40398515014201d401a877d022201cc0068507015a298450d835114ca26440c286f52932213c238879e815b01cc006835500ea5a5c054d80b0682495c7d940a180e600345ab407580e600345ab8b4b168a044401a80a1146e01d41a640a1968a044401a8a41098e0d32039cb4b00e62cb49a680a880e7021c130807316a200d43bd82e716aa130429c88b5117648e4475801b0222084c931942901420914204820326d214445a087a9169d01ce5a88209006a4984460885100e648645a1407380e60b9c5aa40a192aa25640888b51006a498445a88392472031c0508b2d04ca0efc2d385ad0c2a498cb408973121603dc083407380e62d44104803524c223044288111167e24bc056407396a21304bf58073034600d4088822d04ee0992039c0c308122d44260820904ee25544ac811116a200d493088b5107248e406380a1165a09941df85a70b5a035c9319681123e25cc07b80728187030c5a840c7806a2d142d880a081871304bf540ad85ba2d0a054c2771685025661d8a5b25ea297a048c48f1dad023e74c8edf08f23c42041c7a700aa469203bce711d22103c74d404f823640fa01cc035148a2e745e68083022d00765208095044e2e645db827702ee2e1a009cb871482031c01a8b9902862eda006c51300261e1428b802d009e492c28491bb03d607b40068039011e4e24736858f0da21ce400e8699033a198c9458127156a30ec08240398026013c28b814b0a12492c016870900ee006c5c38bad01222904054803919b2049a054c31719263f647e982ef1fa23e3c58588ed1f5501de00980770a2e03340029933025501de054804f001a004c28b814b0a12492c01680ad19d601dc18b824701862ad4a82856f08c5030e0fd8b551686132408c8115143502b6054804f001a1e1400985170a12492c01680ad164a091c51880172a0a0e3c55a83e1093612ec54386fb16aa2d0c264991b14360c6452b40ad8152004c027924b0c4a004c0548c3b009e004c28b814b0b3902a609f85170026013c28487851f72389c564814b00ef16740a582ef310a3f42006c517002600b40278077015a03340a58221001a02a41f180e8801b0f8c00640ad80ee013c0098517029608845d640778026013c925802d011e00740e39223170e29040568b5507c605dc618404f8026145c0a5813f00ee00b406f800f009e248c061404f81be01dc016815d01e6013c91140f38a2e541407994f082bb037c0098517029604fc03b802d019a037606e800e81bf21e400280130a2e08c403b40a9806a052c05480df02ba16c47ea40a9806a00140548a2701062c7a09fc1c70a2e04161038004801b0b9c0a580e9001a057433c40e98296157c33c40d39a0a248c00740c7aa462c140c340778a122eb428b80131482024403b84d909be031c3388c4516aa586c62140c780ee137c26c80130a2e024428484a9005a145c5208bad00361e1406983610e7a1b8c5aa8c451886061406340d394822eb428b801b170e049c66c8317192656443be818680ef004c28b814b012230c4c7a81250639004e01685130a12004c0bf808f0e7219c428b80cd0f0a0b8403b801b01a6488cb1682b31bf607ac0b291ba81a700d408f8bad14822edc16c8e6916bd01de04780cd024e488cb16919d002a03a43488689042e46d4c918257027d004e2898517019a142403b8cd5062e0cbc19a80d3000a081c2d18013021903a606680050036081c2d1817b017e03a40868105263e04dc98492ac81a7145c172812680ef064439480390df61bdc3ae85130a2e14243c282e1024e0b640dd81df006a006c06981ef237612a426c807716e2081c5c59311022d01de03b8200837709741858dd70581069e9a28178824f2eb40938a4083231ca401c86fb0eb6144c28b80cd0a121e140c88dd720aa2aec9118bad14820b84093419180720b0458580cd000a081c11a8191006a16c41384127803604dc5c38aff1926061c06a8c1f024d066e5e283b51489026e1df8fb300da5c4a04bcfd508ea4582012d6a330c650845bb4021805a066c10c83370f0e1444013851906e633ac558809b1576008400a80250126025cc8381a712ba0e9416b8a2c8337529c0eb802d0a32144409d8e4307fe10042ad856915ea07ca0b2c0a50376066c348868908e612ec34f8671007212a460e816505b217345938a732a5203f45c8419b8d221a2423980390ea21bdc0cd84e483771c8c28b81fb0f0a1a44052868908e619c401c84a90976144c34f80cd000a08d4a9485170a260334002817b170d06d68fc8236830745a423c8fd482fb090c7cd412990ee123c09484e11b5e0e8a0b0caf91612102408d846f0166456a078c879001e0f7476b803515f210242f38ba903522d1200fd073003e30648b340918a260242043c26101490146106835f10961f74a0a931c807f184c0dd40278e46)))) (q (q (ReplayFast.packedGroup 6 0x1cc0168aef002609dc13080a905120acc15882d905ca164407a82330ffa465c01180b9018219b423095f728ea11cc12981032ed602f2060cfa51a021e9c41a40b9817202a4009827705660ac416c82e5005a2bbc07a82330ffa465c011828907c602f601a811f01ce2d745c28ba7147e17349e695c6817312a4054801304ee0acc15882d905ca00b457780f504661ff48cb802300ca00cc5b18bcd148a03f45e44065806a047c0738b5d170a2e9c51f85cd180224ba011c02d04c20efc015800d0182008c0618065017a02e427387a7091e3e92061ca93097e1c5c03a406580560194137809909ce125c24a81ff0a8e079a032c397006a075c03240bf863e0302009c01300e502f6c7c8d00817363e441a40a9855e01ca053c2a72d46476a015c1d5005502761bc809c805700ac01a409d9dae2be2046d12901e63d92028c06b098e0142032c11717162c545dd4025849208545f08bdf16ce253c5e4401385c20292005c1f100e600b415f82d905ca004c032882f0016145482a856d003a030401c827f2d6219dc012406580e60b8404a807305ca0b84254812f006a047c061401380e60b9415f802d002600341b9882f023a04bc254807303e20afc009800d105e0b94272802d19d65dac032842d001a0b8401684190a061dac061406580e6004c00682bf095204bc142876b00c902260a2840280cb0b84061401380e60b8401681f1095204bc03285250a4606f4009809520aa488c00d8aff170e29040f1959080270194292807305c202540328dd7208e066429285430a4601cc17081fb274e0b9415882bf005a07c427390550b22022453f8ed7000a065c009408983b20ff40cf406580e60b9416c82bf005a102403284190112030404688cd2e261c5cc2b408d838a003c0af808d31dd022603982bf005a019420c859105ca0ac417083dd0112025601980a48113139428f83ab0ae20fec0814065811201cc15f82e1005a07c4254809d014e012c032951d012a62aa053c1f1005a10b204ec15708590256019842d00960f5c1c280ed035501961bc805e80c7427c87b84dd22d501660028fd5206604e440294248067003401a84df09b212a40198059179a2f145228bcf022e2eec352820b0c2609dc5c58345125e3f345bc814927a5016600f84df09b212a4006851504ee006c02c8a4f17ce58c45ca405984ee029c16c81fb006a047c0314033803e003401a84df09b212a49ed91b50a0e0e5c1f28277023e016401985cd0a2a006c05382d900ca018e03186a516c901965f38b9511522f6a031c01b00c65fec51e8a5100ca291a031c035026e4fbc8df9729215d01665c5819b179900ce01a81130172043200fc029001a00b401a805909be13641df826104ee181404a80630c5218bc03485e7000a459c05590730066555400f85a307ae5a6410d80bd01c1018e04a800d09be136413b8605005200b402c83bf04c20274054821d02820f5cb518e1b016615b4c318b7701a6206408b823d00c61c62054c095001a137c26c82770c0a00a4016803500b2098403485e7003e0f5c911974304ea150c09d9766803f02ac01683dd06f2017c00f409d812a003426f84d904ee1814014802d006a098404e837907ae4f6c03485e700be007c0e2409d812a003426f84d904ee1814016805924460f74b5897f90de2027414b81d70e5d027626f84d9013a25e493c8ad105324dba04ac00d09be136413b8605005a0164bda951b0012488c1ee8545264a02a45fd81d70c3a25e2034c03502262e5c1cc8bc280b3003402c84df2a365ed443c8069019a05ac2859221236a0652034c00d00b2137cbda887907ba14540b182a3084246d202cc0950a2a02540d184df04ee13641df8059175a00d408f802917162f345e28117073201a202cc09510f213640a68ab90a16016204ac0cd09be03dc13b8879013e136400688a3003602545c58bcf2d9e141c5e34095801a029c04a82c0817302e408480e9017d03de13b81d101ee21e426c80cd031a228c082850700b104160e8800d2eb903de43c84df09b22f345e28b8b148a50641da40f3a4b2422a074c6770245036601a80d9268e332206fc1d501be07245c840df83aa56cc42587dd02ea056453940c3964e030c0ac82d914e5031e01a92d7042a22e45c58b5b0fba5952061c1812ade2e42056d073047640d2054c0e1077902860db8a8e80b3117c02c409588c2016203ac52d224900a652080350052293c1728072805301cc36080291496003452885e7021a0b8451e85cd04fa24bc5408a43109607944808a3f25ea291c04a8a44805300a448e8a3c805309dc0868931126a00a4109877b146a1854b838a51014a0cdc2888a490f520ae451d402980520432039c075168601cc1738b55001a00b405485150a1602b40618a4503c2315c01a8c5d0142396437487752aa63154352844d0c2a230a061c073001a01d45a182e7191902b603980751686145400682e70d2e080c8b540a980e6003403a8b4305ce029e34b85fc814301d45a182e716aa04446198035043e230a03ac073001a0d5403a80a1015201d40a540a180e60034535819300e6028403a81110422003450d8351132238e44278a410fde21ac2838a650dc2489c37486f52e4a4e8c2f280a68143064c039800d14d61b04039800d00ea044450d83512bda38e43b386f50a0e) (q (ReplayFast.packedGroup 6 0x1cc15e8f0100e60aec15e802d1e261dc440188e3003e00743fe8825062e0b8474980210ca252b4aa28eb10046166c20c94051de100ee0098e851ce239d4a568e7e803b007c77e8073003e0af401682bb1e261dc43ff879b0ffa465c3ed8013003a10246a4812500763ad47418e9b1dd6043c1b5805b1b6a594c9a882611d7e401477a403b9e02102409286510132103c7578eef1dca091c2cf82910bc23aaa00ec01f005a007477f4023970e378c520401d80e6007c15e8f01003e3abc03982e10576007c78980210ca20c5c172859b280a3bbc20c801c8043004c761401f80e60af401682bb1e261dc43ff879b100a1ecc3ea87fd232e004c01d801f010e01cc15d82bd05c200b4010401f8076007c03982bd005a0aec7898771100a1ecc3ed801300463ddc0e78067072e015c02491791fb201846534049900a1f543fe80491f42563483c40498ca2046c8cb8db50b3e09842e285e3200a3ea44b590a2804700ec00f8073057a00b415d8f130ee21ffc3cd88050f661ff48cb82e10026008c03380491fb241d48cb80550f4e214c1309155048e40148b890a500fe1c02024c0531f361534837402380e60af415d80bd00e60aec15e804905c2008a024c013010a431a01dc01f00e60af401682bb1e261dc43fe87db002600ec7bb9167232e046c0e7806706d6015c8388db52d7201241308651051a4014b2990a68093465c6da859f04c21714188403b803e10240928073057a00b415d8f130ee21ff48cb87970fb600ec5918049015e02e47d19069021e0dac12082a52b4902e6204812506f21e9c7eb810f26a2104c43a887b26ba1e7489b40af8ffe1e6c3fe9197005a004c7d7904b216e37043d3836b04821274ad28df90416038c1f782a4807701cc15e803b20ea01cc15e802d05763c4c3b882e100f3014c3fe403b805a007c03982e100f2102409282bd05763c4c3b887fd0ca2014c01d906680f30de40098067015d014e8cb807880770dac0aa401f80e60af401682bb1e261dc440287d50026007c01d8053010f45dc8668fe72b1a45f2029c03b003e01cc15e802d05763c4c3b887ff0f3620143d987fd232e0b84010c02121063f640b9917a804300842a6807920f500ee00f8073057a00b415d8f130ee220143d987db05ca004c0298087218e42048bc8f891fb201542878171021e329c262848d128200ea043c053003e01cc15e802d05763c4c3b888050faa021c7ea810f12424582043c0132185014e00f8073057a00b415d8f130ee21ff48cb831705ca0b840438fd900a62e1c520817120fa64140e5942100d60352043c07305c20aec15e802d1e261dc43fe9197104a007c05c831705ca031caa28053170e290404387a7156e2eda029c073057a00b415d8f130ee21ff405c801f05c2465c40287b30ffe1e6c0608073057a00b43b8880111ba1ff43ed841900a5031e03982bd005a1dc43ff879b05763f4c0ed8f9a8183008c05ecfd91f0a05cc7a24023804652c403c8f408173007c03982bd005a0aec78987710ffe1e6c00990c70172153486040b99f5a076c7cb408580263c5c2a68f4e803f01cc18b82e505c2007c00e404980e60af401682bb1e261dc43fe91970109007e0398049003e0af401682bb0fb602647eb810f083241cc390914c810b01cc170802d00f23d0a00fc07305c20c5c1728085003b02946c8801f003902160248073057a00b415d8f130ee2200446e87fd0fb6026420c80531faa41c44fe914a80a701cc15e82bb0172043c02990750e42453a029c07305760af405c810f104a465c17082230ca25514aa78287069202f41b68cf305fa0f5404085c3280a014c04280fb0c6a4be42cb82a0817b01e483540b99fb23e6cbf28fc881330de40574079810e1e9a024c01300e60af486384a9005a0aec78987710ffa465c3cb831705c201245c38a41024a08341ab884b113a2eb485a8af321863eac8248471087101260098073057a00b415d8f130ee220143df87fd232e1f6c1728223019e10648618fab217241243d38dc106da33cc1ea808100aa02a44a980fb026a04c41f78aac80730f348424013802601ca011cf1503b63c82010cfa303b63f8a009c2af00260084024802305c2029416c8039043614540a7814d02d651c4aeb80eb0aba1d7449e403980260abc01082e1014a0b9416c82b3007200960ea95b3004a000201cd3950092109c675881f0195009601a8079004a2d6a011c0130042109c0664021855e00b415882b305ca0b6417080a5007263dc05c8021322602640ef87552d5900860ea80012b6600ac53980790a32259c0108023307901e601a802500f22e5a05cc2e105b20b94009828900a200cc28a850b017a0494585829080a312a401a82e505c2047c16c81d514e62c9c60e80fd21b22e4442581c880730abc01682e1014a098415982b11e261dc43fe919705ca00e400d80b9001a03040618ecd21e63ecc028854d20b1030e3669878818309847cf805130f25fec09b8fe10f4e3a5a05cc2af05ca0b840528261056600b41588f130ee21ff48cb80392b660b4a028cecd0f4e43ca01cc4a905c20b641728035023e02e40068033036601941028039053a014452740b9803612a413082e105b20b940008315000a2c9c30580c701bd02c6c01835e8153035c06d80b080470efc55a8005037e26040968b208027) (ReplayFast.packedGroup 6 0x3c4a8d8161016648841bd96e922b500be8ed969f013a11bc04b83bf0252456a013c0730026160c00380f506ee201442e8003003a008416080171fbe027c3ff879b0ffa465c17283d1256e387cabc846f081206a4a8d802720d6524c83640278b0601cc6e087a70f222624708896501ae05bc31b90d90f8e03fa010c073057a096c2048e1f0306476a00bc01d000601cc003801331ea2be42048fd504b60b04338817c8007001c07a8377100a21740018021001e005c23a82a902a23dda00bce99007239c2001c01d00e6001c07a8377100a004c00b82c100423a4c76687bf000a0aa42089085035a11bcb3f8139000601ecb4483bf00e60b6417282e1016e00340138f0502520272013c20b02021f1c8c687dd109a4f7c05895b70311008600e80730026005c160800701ea0ddc402885d0f7e00840028411210a387c87981ad027201ac00140218ce20084c7a908480433c8c1218f14803b001c007401780e60af40038017003a3b7c04782a91d01007603982bd000e00b47ea801d2d46562c8b4401d80e60af47ea82e1000e03d41bb87fd104a160c01680131eca41843a090b100aa0bac0879351221e029493c82610119005e00e8007005a487c039801d002e0af4003800f2b163c0200ec073057a001c07a802d003a003c06e92b6803b0ddc402885d000e387c007401780e6001c07a8377100a21743fe919705c200b405282611d261e9c7cc83a71c3d001e0398013003a005c003401980263bdc760822b1d6d005ea42842715720b0200ac4092cdd001e00e8073005a004c00b8ecd000e3acc7628f0f1d02160ca8687fd10061e5c4718015057e012c78887170c6223b40058f0912b612bc2628f052416091ca8e81cf0d663bca00ac017000e00b4787801d1d9a3a040098ec520ee3af4890864100623bca003c017005a3bfc016801d002e01cc0038015057e004c77d8ec31e0207140304015800a00f4003802d003a005c03996b3100a1f543fe919710263b3417282e100260b0400c84091a92103cb16945b077e005403b8ead1de206b408788f912fe13244b2401980e60074002803d000e005cb5987fd232e20042be8ecd05ca0b8426e80151dde1bb4749401580260b042c783e50832009cc3080590d26546c00a8011264a014c050961332261a1a003c017003a01cc1728013000a002c16080070812103c00c802f1ddd001e00e800b000a00f400b96b3100a1efc3fe9197100215f4766801309ba3abc7498eb9035a59fc32080071dde0124a7b4017805a005c8b3803700e6007400b822f0ffa204c87980130b0600847bb803b0812046c0e78067048e0e5c02b945b00b20b0482a83bf124e028c3808979214101662c782fa8077005c00e90f3004200dc039822f1002237440188e30ffa465c01d82bf003e160c01b822f1002237440188e321e6004c861825522d241c415a83bf12e21d94476403b802e007487980211eee00dc11788010b06137440287bf002600ec7ea817100b100ee87990a31fc259fc0409151006310644bc401fa0f2007c8bc4021803a005c879807305ca004c00582c10042046c0138018804300dc11788050f7e00147ea967f010200848a5401f8b0600dc92d81b50e2e15442aa85bf0b824efc33d87750191005e016807329761ffc3cd801700760afc00f916320e6076c8b5401f8076005c00f840929761ff48cb8813002641540028067081e01cc15f801d06f20b9402f806d07c20344a2d839700a600c41d2862d01de09cc030c651114900ee00b801f00e6007417282e1005a004c160803b0afa00dc00c9163001a02b40ea853d3052070201dc073002600741608017003e1024172802d003258b41df8005081e00bc55a906b00763f2200bc01f00e60074009801700b7002c16040178812049403994bb0ffa1e5c2be803705ca00b4009962d233a0efc00b84f5000a0064579800d0d12249c27280a309061c04a2391312cc206c201dc1710279007e00f802d20e601cc17080792975007e00f801d001601cc15f812f2976200446e87fd232e15f401b837905ca00b4009800500be02ec06892f930620efc04d83e10b86014c018803b074a018c139914f04c252fa029c01305a642648a4804984c2251201dd25b0d8e1544a0340239e763d5c0ed8f5c803f01cc009801d0582008c2c782e505c2001400f802708320e54a8d869300de005476d8088804701cc009801d058219c4a5d87fd2356465c400857d006e1f647d980051f3613743d38fa701de098416689451f910086013841900e1007ea5d88050f7e1ff48cb88130afa004c00f810f004601543d3802126a2516c8734023a0a21bb48354021a97620143df80370152004c00f810f0ffe1e6c3fe91970afa01546e09351058a439cb3f81ad0aae01f40dc816f00d60c8430a8e10803f42e44c290a8803b07dc0168073057a1f6c15d831700263c4c3b887fd1006238c00f801d004600846a4803b1d323acc7848f11039e11dc328859f0bc625ea01dc0131a92008c01d840f1e02221c4128e93295a553c7588ef10b36091c78184530602062a011c01322d63c3c74d8ec7295a3c2a010c01d003e01cc15e802d05763c4c3b887fd104a1f6c009822300423a647598ec51d023c246c18f110ca2551423b8423058e0a0478287110e16091c779803506da183c2064021803e))) (q (ReplayFast.packedGroup 5 0x5e001900d000a182c7c74015800640ca008c00700e6016c000c3bf000e01cc18b82af05760af400088790021000603982bd05760abc18b8013077e0b64003801100060efc0fd84a907ae029401a866f003600041308b272d8e00147518ff320663e3c81a9021026205b40d2808b01f200fc74e91b08027025400340118006010c007400780e60b84001903100e6001c15d801103e20b9405282bf05760ac400a95b3000609840068019018614544bc8013002e08e47548ff70452410a009c0030026013c5dc401585ca56cc0eb82bb05ca029415f82b1001a0a5c00c80c3028e5c7428a80030216082c8f1803502f25564034804f04fa00545ca4019801a00a428a97fa802f13245d6801580060314363828b2085004e001903f02a64102003c073000e029400182e500260efc13088451d4640cc0418ff28027000c51f81e520650046001900c800f000cbc48ea28007001c00180aa800f0044039801d12be201442e8003000e0b84016801500ea2c24009812f057e24e409082ab002e3cbc841824322f9005e204802d15ba2fcc27b8569034d005603980130576002a009c013002a19c4001802d002e459c04f801d12be1ffc3cd80450b12000c0169073015a339476883eb2a12390200bc01d161200442c48369000e00b4b518b7704860fac7208133054a001200ac01d000600b4134401380e60044204801d000e00b400982c104b6005406e8b08802b0044204807300260b0412d801d000e00b41e880a68023000c055801d12be201442e8003005a387c8b34003802e0074039800305760044766950d0ffa0afc12580150812102c1268018802f0044003802d243e005600e807300060aeca86880510ba001c4c1800b2d1100460018017008e073400a8010802f0074039803706ee1ffc3cd880510ba1ff400182bf057604bc003802d002210440058e771612039400b801f1f12090c7a2401f882210240098f2f15ba3d3c0f4822b1e91005e01190f280230074039803706ee200446e880311c6201442e87fd232e000c15f82bb1c3e260c87983cf0016007a001c00701ea0ddc00e8017100a21740018021005e00b474980272452024c03981a9000e0b940088b0908de546ca978ef880230efc76b968909d6004402e8ad0804f01cc00380f506ee201442e8017003a0b94013402f802e01cc00380f506ee201442e801d05ca1024013d1db13060efcc7a8ed72d1211bc273848f1df10086003807305ca004c160825b0812476c4c18295106a0efc04884e6802f00740018073000e03d41bb880510ba1ff4443858305ca004c00b8fdf00420b04013802f0812046c0d490c322c2) (q (ReplayFast.packedGroup 4 0xb94000800709520b64007800b05b221e4417821b0a2a063c2ae838c802300140398007014a00cc0284005800601cc1728001067200d4002802b206640d428a823e800b01cc172800105b2029419c800700660092000c003000e001443c800100e60b6425480112b7e0d6a007d5bf00c900160018073000a0af400082d9000e02dc806800d002612a403240058006000403982d9000e12a44d680050ada56fcc318017034200d40078369002a0dfc31a88551fe608942cd8169016a00445d44005800640d40018073000a403400082d9000e20bc006801300062ea438b9036800b000c000807305b2001c15782bb206a000c00c86f9024a26cc20c8015000600147518ff31f1e5b1c955808b20510066008804c8027081405f801a802300340154001800e01cc1df80130002004404f887907ba006415982bf04a207ec00a80030ce20f741cb84a91d463fcc8018cb11da65234355899d2a56036200cc003206a001c43c800f013e07ec005800315de03d400a8ea3000612a48068ff31f1e40dc02a84790e2e006445b840906c6193c059902e803301cc9238aed06fe010442a885b10b218dc8cb88e311ba00640b48dc10f4e436406b87c703e900660018fed1f1625c47fc4017800640d2008c00100e6004415f8016802301cc00080110562) (ReplayFast.packedGroup 1 0x16807305c2000c00384a900e60b9400080050022002c16c84eb001a1454004800e8017000c008800500e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39400 : (runProg 6 (evenMask 217) (s39400,get4 s39400 0) p39400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 39] [30] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h76 h84 h86 h88 h92 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z7219 u82 82),(R u1 Z3 1)⟩,⟨Z758,Z4858,Z758,Z758⟩,⟨Z1919,Z5462,Z1919,Z1919⟩,⟨Z2796,(R (R Z6423 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z201 1),Z3684,(R (R Z7396 u83 83) u116 116),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5007 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2162 u46 46),Z5607,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2990 u26 26),(R (R Z6728 u68 68) u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3860,(R Z7730 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1479,Z5138,Z1479,Z1479⟩,⟨Z2338,(R Z5772 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4470,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1736,(R (R Z5361 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u49 Z2547 49),(R Z6006 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R Z7028 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3542,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u65 Z26 65)⟩,⟨(R Z810 u76 76),(R Z4910 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u110 Z1959 110),(R Z5532 u26 26),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u127 Z2837 127),(R Z6558 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z249,Z3722,(R Z7476 u116 116),Z249⟩,⟨Z1274,(R Z5033 u76 76),Z1274,Z1274⟩,⟨Z2237,Z5675,Z2237,Z2237⟩,⟨(R u63 Z3019 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,Z7758,(R u65 Z441 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5177 u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u110 Z2398 110),Z5810,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3208,Z6896,Z3208,Z3208⟩⟩,⟨⟨Z669,Z4635,Z669,Z669⟩,⟨Z1789,(R (R Z5377 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u113 Z2632 113),Z6078,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R (R Z7065 u83 83) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3601,(R (R Z7291 u82 82) u116 116),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4943 u22 22) u76 76) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2027 u104 104),(R (R Z5552 u26 26) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6624,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z286,Z3764,(R (R Z7613 u40 40) u104 104),Z286⟩,⟨(R Z1339 u82 82),(R (R (R Z5074 u22 22) u26 26) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2254,Z5719,Z2254,Z2254⟩,⟨Z3071,(R Z6810 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R Z484 u26 26),(R Z4115 u76 76),Z7790,(R Z484 u26 26)⟩,⟨(R Z1552 u86 86),(R (R (R Z5328 u22 22) u26 26) u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R Z2479 u40 40),(R Z5842 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3233 63),(R Z6927 u83 83),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u110 Z707 110),Z4757,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1820,(R (R Z5395 u22 22) u86 86),Z1820,Z1820⟩,⟨(R u49 Z2705 49),Z6166,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3380,(R Z7134 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3642,(R (R Z7359 u83 83) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1129,(R (R (R Z4972 u26 26) u76 76) u106 106),Z1129,Z1129⟩,⟨(R Z2133 u106 106),(R Z5573 u26 26),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3817,Z7700,(R u15 Z318 15)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5104 u26 26),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2289 u106 106),Z5742,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3118 u116 116),(R Z6846 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4270 u22 22) u86 86),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u79 Z550 79)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R (R Z5344 u22 22) u86 86),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u113 Z2530 113),(R (R Z5927 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),Z6995,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4798 u22 22) u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z5414 u22 22) u86 86),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2756,(R Z6272 u83 83),Z2756,Z2756⟩,⟨Z3437,(R Z7164 u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z7238 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),Z4870,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1924,Z5484,Z1924,Z1924⟩,⟨(R Z2804 u86 86),(R (R Z6506 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3701,(R (R Z7446 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1235,(R Z5011 u76 76),Z1235,Z1235⟩,⟨Z2211,(R Z5618 u106 106),Z2211,Z2211⟩,⟨Z2998,(R Z6733 u68 68),Z2998,Z2998⟩⟩,⟨⟨Z406,Z3866,Z7739,Z406⟩,⟨Z1490,Z5142,Z1490,Z1490⟩,⟨(R u110 Z2377 110),Z5784,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3177,(R (R Z6875 u68 68) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z632 15),Z4534,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1754,(R (R Z5365 u22 22) u86 86),Z1754,Z1754⟩,⟨(R u49 Z2551 49),(R Z6024 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),(R Z7035 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3560,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4915 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1969,(R Z5537 u26 26),Z1969,Z1969⟩,⟨(R u127 Z2847 127),Z6568,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z262,Z3729,(R (R Z7581 u40 40) u104 104),Z262⟩,⟨Z1285,(R (R Z5038 u76 76) u106 106),Z1285,Z1285⟩,⟨Z2242,(R Z5689 u106 106),Z2242,Z2242⟩,⟨(R u63 Z3031 63),(R (R Z6762 u68 68) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3911 u22 22) u86 86),(R Z7766 u116 116),(R u65 Z450 65)⟩,⟨Z1527,Z5188,Z1527,Z1527⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5817 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3213 110),(R (R Z6901 u82 82) u83 83),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z682,Z4714,Z682,Z682⟩,⟨Z1798,(R (R Z5381 u22 22) u86 86),Z1798,Z1798⟩,⟨Z2653,Z6098,Z2653,Z2653⟩,⟨Z3335,(R Z7079 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R (R (R Z7325 u40 40) u83 83) u104 104),(R u65 Z68 65)⟩,⟨Z1038,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1038,Z1038⟩,⟨Z2084,(R Z5556 u26 26),Z2084,Z2084⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6631 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z295,Z3771,Z7618,Z295⟩,⟨Z1361,(R (R Z5078 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2258,(R Z5725 u106 106),Z2258,Z2258⟩,⟨Z3092,(R Z6829 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4127 u22 22) u86 86),(R (R Z7798 u40 40) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5332 u22 22) u26 26) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u104 104),(R Z5849 u106 106),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3238 63),Z6941,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4786 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1827,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1827,Z1827⟩,⟨(R u113 Z2727 113),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3395,(R (R Z7145 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z152,Z3651,(R Z7368 u83 83),Z152⟩,⟨Z1148,(R (R Z4976 u26 26) u76 76),Z1148,Z1148⟩,⟨Z2139,(R Z5578 u26 26),Z2139,Z2139⟩,⟨(R u113 Z2955 113),Z6682,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3828,(R Z7709 u116 116),(R u79 Z335 79)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R Z5109 u26 26),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R Z2293 u76 76),Z5747,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3127 63),(R (R Z6853 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4278 u22 22) u86 86),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5349 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R Z5954 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4817 u26 26),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1881,(R Z5418 u26 26),Z1881,Z1881⟩,⟨Z2774,Z6310,Z2774,Z2774⟩,⟨Z3452,(R Z7171 u116 116),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R (R Z7245 u82 82) u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z4878,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1943,(R Z5517 u26 26),Z1943,Z1943⟩,⟨(R u63 Z2811 63),Z6540,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,Z7459,(R u65 Z226 65)⟩,⟨(R Z1256 u26 26),(R Z5017 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2218,(R Z5637 u106 106),Z2218,Z2218⟩,⟨Z3009,(R Z6740 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R (R Z7748 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1496,Z5146,Z1496,Z1496⟩,⟨(R u110 Z2384 110),(R Z5796 u106 106),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3188,(R (R Z6882 u68 68) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z646 79),Z4550,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1761,(R (R Z5369 u22 22) u86 86),Z1761,Z1761⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6040 u83 83),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨(R u127 Z3300 127),(R Z7047 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R (R (R Z7273 u40 40) u82 82) u104 104),Z35⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4919 u76 76),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z1998 u40 40),(R Z5542 u26 26),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2855,(R (R Z6602 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z270 u22 22),Z3739,(R Z7594 u116 116),(R Z270 u22 22)⟩,⟨(R u92 Z1317 92),(R Z5043 u76 76),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2246,Z5702,Z2246,Z2246⟩,⟨(R u127 Z3050 127),(R (R Z6774 u68 68) u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z460,(R (R (R Z4057 u22 22) u76 76) u86 86),(R (R Z7776 u40 40) u104 104),Z460⟩,⟨Z1536,(R (R Z5316 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5822 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3218,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4737 u26 26) u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1808,(R (R Z5385 u22 22) u86 86),Z1808,Z1808⟩,⟨Z2664,Z6118,Z2664,Z2664⟩,⟨Z3353,Z7118,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R (R (R Z7346 u40 40) u83 83) u104 104),(R u1 Z89 1)⟩,⟨Z1063,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1063,Z1063⟩,⟨Z2107,(R Z5562 u26 26),Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R (R (R Z6641 u40 40) u104 104) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3794,Z7689,(R Z299 u86 86)⟩,⟨(R u92 Z1371 92),(R (R Z5082 u22 22) u86 86),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2262,(R Z5732 u106 106),Z2262,Z2262⟩,⟨(R Z3097 u28 28),(R (R Z6836 u68 68) u116 116),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4186,(R Z7809 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5336 u22 22) u26 26) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z5855,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z6982,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4790 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1834,(R (R Z5404 u22 22) u86 86),Z1834,Z1834⟩,⟨(R u113 Z2738 113),(R Z6211 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3413,(R (R Z7152 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3666,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R Z164 u20 20)⟩,⟨(R u88 Z1159 88),(R Z4991 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2146,Z5594,Z2146,Z2146⟩,⟨Z2965,(R Z6713 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R (R Z7713 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1454,Z5117,Z1454,Z1454⟩,⟨Z2314,Z5752,Z2314,Z2314⟩,⟨(R u63 Z3140 63),(R Z6858 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z580,(R (R Z4294 u22 22) u86 86),Z7836,Z580⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5353 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),(R Z5970 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4821 u26 26),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,(R Z5423 u26 26),Z1894,Z1894⟩,⟨(R Z2778 u22 22),(R (R Z6324 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3458,(R (R Z7179 u82 82) u83 83),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R Z7252 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u110 Z1955 110),(R (R Z5525 u26 26) u106 106),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u63 Z2824 63),(R (R Z6544 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R (R Z7469 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1262,(R (R Z5022 u76 76) u106 106),Z1262,Z1262⟩,⟨Z2225,Z5661,Z2225,Z2225⟩,⟨(R Z3015 u106 106),(R (R Z6745 u68 68) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R (R Z7753 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1503,(R Z5158 u106 106),Z1503,Z1503⟩,⟨(R u110 Z2394 110),Z5803,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R Z3198 u46 46),Z6891,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z657 79),Z4574,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1770,(R (R Z5373 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u49 Z2597 49),Z6070,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,(R Z7058 u83 83),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R Z7282 u82 82),(R u1 Z39 1)⟩,⟨Z934,(R (R (R Z4939 u22 22) u76 76) u86 86),Z934,Z934⟩,⟨Z2016,(R Z5547 u26 26),Z2016,Z2016⟩,⟨(R Z2880 u40 40),Z6610,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z275,Z3760,(R (R Z7605 u40 40) u104 104),Z275⟩,⟨Z1324,(R Z5052 u76 76),Z1324,Z1324⟩,⟨Z2250,(R Z5710 u106 106),Z2250,Z2250⟩,⟨(R u127 Z3061 127),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4078 u76 76),(R (R Z7781 u40 40) u104 104),(R Z480 u26 26)⟩,⟨Z1545,(R (R Z5323 u22 22) u86 86),Z1545,Z1545⟩,⟨(R (R Z2475 u40 40) u46 46),Z5837,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u110 Z3222 110),(R Z6916 u82 82),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4744 u76 76) u106 106),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1814,(R (R Z5389 u22 22) u86 86),Z1814,Z1814⟩,⟨(R Z2672 u20 20),(R (R Z6143 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3372,Z7129,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R Z7352 u83 83),(R u1 Z101 1)⟩,⟨(R Z1071 u86 86),(R (R Z4968 u26 26) u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2122,(R (R Z5568 u26 26) u106 106),Z2122,Z2122⟩,⟨(R u49 Z2930 49),(R (R Z6645 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R Z7694 u116 116),(R u15 Z309 15)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5086 u22 22) u86 86),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2273,(R Z5736 u106 106),Z2273,Z2273⟩,⟨Z3109,(R (R (R Z6841 u40 40) u68 68) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4259 u22 22) u26 26) u86 86),(R (R Z7818 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5340 u22 22) u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2525 113),Z5879,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),(R Z6989 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4794 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5409 u22 22) u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2745 113),(R Z6230 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3432,(R (R Z7157 u40 40) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z194,Z3677,(R (R Z7389 u83 83) u116 116),Z194⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5002 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2156,Z5602,Z2156,Z2156⟩,⟨Z2986,(R Z6722 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z354,Z3848,Z7718,Z354⟩,⟨Z1465,Z5125,Z1465,Z1465⟩,⟨(R u110 Z2327 110),Z5760,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3153 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u28 28),(R (R Z4308 u22 22) u86 86),(R Z7847 u116 116),(R Z590 u28 28)⟩,⟨Z1712,(R (R Z5357 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R Z6000 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4842 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,(R Z5447 u106 106),Z1901,Z1901⟩,⟨Z2787,Z6346,Z2787,Z2787⟩,⟨Z3465,(R (R Z7187 u82 82) u83 83),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z4859,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1920,Z5463,Z1920,Z1920⟩,⟨(R Z2801 u86 86),Z6444,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,(R Z7397 u83 83),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5008 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2189,Z5608,Z2189,Z2189⟩,⟨(R Z2991 u26 26),(R Z6729 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u88 Z382 88),Z3861,(R Z7731 u116 116),(R u88 Z382 88)⟩,⟨Z1480,Z5139,Z1480,Z1480⟩,⟨Z2341,Z5775,Z2341,Z2341⟩,⟨(R u127 Z3165 127),(R Z6869 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4510,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1737,(R (R Z5362 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u49 Z2548 49),(R (R Z6017 u68 68) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),Z7029,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3543,(R Z7260 u82 82),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4911 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1960,(R Z5533 u26 26),Z1960,Z1960⟩,⟨(R u127 Z2840 127),Z6562,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z251,Z3724,(R Z7480 u116 116),Z251⟩,⟨Z1280,(R Z5035 u76 76),Z1280,Z1280⟩,⟨Z2238,Z5678,Z2238,Z2238⟩,⟨(R u63 Z3023 63),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R Z7760 u116 116),(R u65 Z446 65)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5181,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u110 (R Z2399 u106 106) 110),Z5814,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨(R u110 Z3209 110),(R Z6898 u116 116),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z671,Z4679,Z671,Z671⟩,⟨Z1791,(R (R Z5378 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u113 Z2634 113),Z6082,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,(R Z7066 u83 83),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R Z7292 u82 82),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2028 u104 104),(R Z5553 u26 26),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6626,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z288,Z3765,(R (R (R Z7615 u40 40) u104 104) u116 116),Z288⟩,⟨Z1341,(R (R Z5075 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2255,Z5722,Z2255,Z2255⟩,⟨Z3073,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R Z485 u26 26),(R Z4118 u76 76),(R Z7794 u116 116),(R Z485 u26 26)⟩,⟨Z1553,(R (R (R Z5329 u22 22) u26 26) u86 86),Z1553,Z1553⟩,⟨(R u110 Z2492 110),(R Z5843 u106 106),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u63 Z3234 63),(R Z6930 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4761 u106 106),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1821,(R (R Z5396 u22 22) u86 86),Z1821,Z1821⟩,⟨(R u49 Z2706 49),(R (R Z6172 u82 82) u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3392,Z7135,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3644,(R Z7360 u83 83),Z146⟩,⟨Z1141,(R (R Z4973 u26 26) u76 76),Z1141,Z1141⟩,⟨(R Z2134 u106 106),(R Z5574 u26 26),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z6656,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3820,(R Z7702 u116 116),(R u15 Z320 15)⟩,⟨(R u92 Z1433 92),(R Z5105 u26 26),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5744,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3124,(R Z6847 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4271 u22 22) u86 86),(R (R Z7825 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u92 Z1645 92),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2531 113),Z5931,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),Z6996,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4799 u26 26),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5415 u22 22) u86 86),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2761,(R Z6276 u83 83),Z2761,Z2761⟩,⟨Z3439,Z7165,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R Z7239 u82 82),(R u1 Z11 1)⟩,⟨(R u15 Z763 15),Z4871,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1930,(R Z5509 u26 26),Z1930,Z1930⟩,⟨(R Z2805 u86 86),(R (R Z6507 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z218,Z3703,(R Z7450 u116 116),Z218⟩,⟨Z1248,(R Z5012 u76 76),Z1248,Z1248⟩,⟨Z2212,Z5619,Z2212,Z2212⟩,⟨Z3002,(R Z6735 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R (R Z7741 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1491,Z5143,Z1491,Z1491⟩,⟨(R u110 Z2378 110),Z5790,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3182,(R Z6876 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),Z4538,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1757,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1757,Z1757⟩,⟨(R u113 Z2572 113),(R Z6026 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),(R (R Z7037 u82 82) u83 83),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,(R Z7267 u82 82),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4916 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 Z1970 110),(R Z5538 u26 26),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u127 Z2849 127),Z6570,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z265,Z3730,Z7586,Z265⟩,⟨Z1286,(R (R Z5039 u76 76) u106 106),Z1286,Z1286⟩,⟨Z2243,(R Z5691 u106 106),Z2243,Z2243⟩,⟨(R u63 Z3037 63),(R (R Z6770 u68 68) u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3986 u22 22) u86 86),(R Z7767 u116 116),(R u65 Z452 65)⟩,⟨Z1530,Z5192,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,(R Z6906 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z683,Z4715,Z683,Z683⟩,⟨Z1799,(R (R Z5382 u22 22) u86 86),Z1799,Z1799⟩,⟨Z2655,(R Z6102 u82 82),Z2655,Z2655⟩,⟨Z3341,(R (R Z7100 u40 40) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z7330 u83 83),(R u65 Z70 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z4948 u22 22) u76 76) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2090,(R Z5558 u26 26),Z2090,Z2090⟩,⟨Z2912,(R (R Z6634 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z296 u86 86),Z3773,(R Z7620 u116 116),(R Z296 u86 86)⟩,⟨(R Z1364 u28 28),(R (R Z5079 u22 22) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z5728,Z2259,Z2259⟩,⟨(R Z3094 u28 28),(R Z6830 u68 68),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4142,(R (R (R Z7800 u40 40) u104 104) u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z5333 u22 22) u26 26) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R Z5850 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),Z6960,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z714,(R (R Z4787 u22 22) u86 86),Z714,Z714⟩,⟨Z1828,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1828,Z1828⟩,⟨(R u113 Z2731 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3397,Z7146,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3658,(R (R (R Z7370 u40 40) u83 83) u104 104),Z159⟩,⟨(R Z1153 u24 24),(R (R Z4978 u26 26) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,(R Z5581 u26 26),Z2140,Z2140⟩,⟨(R u113 Z2956 113),Z6688,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,Z7710,(R u79 Z340 79)⟩,⟨Z1447,(R Z5111 u26 26),Z1447,Z1447⟩,⟨(R (R Z2294 u76 76) u106 106),Z5748,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),(R Z6854 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4282 u22 22) u86 86),(R (R Z7832 u40 40) u104 104),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5350 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),(R Z5958 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,Z7004,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),(R Z4818 u26 26),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1885,(R Z5420 u26 26),Z1885,Z1885⟩,⟨(R Z2775 u22 22),Z6318,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3454,Z7172,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R Z7246 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4879,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5518 u26 26),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u63 Z2814 63),(R (R Z6541 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R (R Z7461 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R Z1257 u26 26),(R Z5019 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2219,Z5640,Z2219,Z2219⟩,⟨(R Z3012 u106 106),(R (R (R Z6741 u40 40) u68 68) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z420 1),Z3875,(R (R Z7749 u40 40) u104 104),(R u1 Z420 1)⟩,⟨Z1497,Z5147,Z1497,Z1497⟩,⟨(R u110 Z2388 110),(R Z5797 u106 106),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3190,(R Z6884 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z647 79),(R Z4561 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1762 u106 106),(R (R Z5370 u22 22) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2594,Z6042,Z2594,Z2594⟩,⟨Z3316,(R Z7051 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u1 Z36 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4920 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2001 u40 40),(R (R Z5544 u26 26) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R (R Z6603 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z271 u22 22),Z3756,Z7597,(R Z271 u22 22)⟩,⟨(R u92 Z1318 92),(R Z5045 u76 76),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2247,Z5703,Z2247,Z2247⟩,⟨(R u127 Z3051 127),(R (R (R Z6776 u68 68) u83 83) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z463,(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R Z7777 u40 40) u104 104),Z463⟩,⟨Z1538,(R (R Z5317 u22 22) u86 86),Z1538,Z1538⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5828,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3219 110),(R Z6912 u82 82),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4740 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1809,(R (R Z5386 u22 22) u86 86),Z1809,Z1809⟩,⟨(R Z2669 u20 20),Z6130,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3357,(R (R Z7121 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z7348 u83 83),(R u1 Z90 1)⟩,⟨Z1064,(R (R Z4952 u26 26) u76 76),Z1064,Z1064⟩,⟨Z2108,(R Z5563 u26 26),Z2108,Z2108⟩,⟨(R u49 Z2926 49),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z300,Z3795,(R (R Z7690 u40 40) u104 104),Z300⟩,⟨(R u92 Z1377 92),(R (R Z5083 u22 22) u86 86),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2263,(R Z5733 u106 106),Z2263,Z2263⟩,⟨Z3100,(R Z6837 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z512,(R (R Z4254 u22 22) u86 86),Z7810,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5337 u22 22) u26 26) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z5858,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),Z6984,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z718,(R (R Z4791 u22 22) u86 86),Z718,Z718⟩,⟨Z1838,(R (R Z5405 u22 22) u86 86),Z1838,Z1838⟩,⟨(R u113 Z2739 113),(R Z6212 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3417,(R (R Z7153 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3670,(R (R (R Z7381 u40 40) u83 83) u104 104),(R Z165 u20 20)⟩,⟨(R u88 Z1165 88),(R Z4998 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2150,Z5598,Z2150,Z2150⟩,⟨Z2966,(R (R Z6714 u68 68) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R (R (R Z7715 u40 40) u104 104) u116 116),(R u79 Z346 79)⟩,⟨Z1455,Z5121,Z1455,Z1455⟩,⟨(R Z2318 u46 46),(R Z5754 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3149,(R (R Z6860 u68 68) u116 116),Z3149,Z3149⟩⟩,⟨⟨Z587,(R (R Z4298 u22 22) u86 86),(R Z7841 u116 116),Z587⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5354 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z5990 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4822 u26 26),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,(R (R Z5424 u26 26) u106 106),Z1896,Z1896⟩,⟨(R Z2779 u22 22),Z6326,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3460,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R (R Z7254 u82 82) u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R (R Z4907 u26 26) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1956,(R Z5527 u26 26),Z1956,Z1956⟩,⟨(R u63 Z2826 63),Z6548,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3718,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z238 65)⟩,⟨Z1267,(R Z5023 u76 76),Z1267,Z1267⟩,⟨Z2229,Z5667,Z2229,Z2229⟩,⟨(R Z3016 u106 106),(R Z6746 u68 68),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,Z7754,(R u65 Z434 65)⟩,⟨Z1504,Z5163,Z1504,Z1504⟩,⟨(R u110 (R Z2395 u106 106) 110),Z5805,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨(R Z3200 u46 46),Z6893,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z658 79),Z4575,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1786,(R (R Z5374 u22 22) u86 86),Z1786,Z1786⟩,⟨(R u49 Z2598 49),(R (R Z6073 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R (R Z7284 u82 82) u116 116),(R u1 Z40 1)⟩,⟨Z935,(R (R (R Z4940 u22 22) u76 76) u86 86),Z935,Z935⟩,⟨Z2019,(R Z5548 u26 26),Z2019,Z2019⟩,⟨(R Z2881 u24 24),Z6612,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z277,Z3761,Z7607,Z277⟩,⟨(R u92 Z1326 92),(R Z5054 u76 76),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2251,Z5713,Z2251,Z2251⟩,⟨(R u127 Z3062 127),(R Z6788 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z481,(R Z4098 u76 76),Z7782,Z481⟩,⟨(R Z1547 u86 86),(R (R Z5325 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z5838 u106 106),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u110 Z3223 110),(R Z6921 u83 83),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4747 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1815,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1815,Z1815⟩,⟨(R Z2673 u20 20),(R (R Z6144 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3373,(R (R Z7130 u40 40) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R (R (R Z7355 u40 40) u83 83) u104 104),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),(R (R Z4969 u26 26) u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2125,(R (R Z5569 u26 26) u106 106),Z2125,Z2125⟩,⟨(R u49 Z2932 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3811,Z7695,(R u15 Z314 15)⟩,⟨(R u92 Z1424 92),(R (R Z5087 u22 22) u86 86),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2274,(R Z5737 u106 106),Z2274,Z2274⟩,⟨(R u92 Z3110 92),(R Z6842 u68 68),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4262 u22 22) u86 86),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u15 Z519 15)⟩,⟨(R Z1629 u28 28),(R (R Z5341 u22 22) u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2526 113),Z5895,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z6990,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4795 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5410 u22 22) u86 86),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2750,(R Z6256 u83 83),Z2750,Z2750⟩,⟨Z3433,Z7158,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3680,(R Z7390 u83 83),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5004 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2157 u46 46),Z5604,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2987 u26 26),(R Z6723 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z364,Z3849,Z7722,Z364⟩,⟨Z1470,Z5127,Z1470,Z1470⟩,⟨(R u110 Z2328 110),(R Z5768 u106 106),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3154 127),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u28 28),(R (R Z4310 u22 22) u86 86),Z7848,(R Z591 u28 28)⟩,⟨Z1723,(R (R Z5358 u22 22) u86 86),Z1723,Z1723⟩,⟨(R u49 Z2544 49),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4852 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,Z5452,Z1905,Z1905⟩,⟨Z2790,Z6410,Z2790,Z2790⟩,⟨Z3467,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7221 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4864,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,Z5469,Z1922,Z1922⟩,⟨(R Z2802 u86 86),Z6446,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u1 Z207 1),Z3688,(R (R Z7416 u40 40) u104 104),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5009 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2191,(R Z5610 u106 106),Z2191,Z2191⟩,⟨Z2992,(R Z6730 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u88 Z393 88),Z3863,(R (R Z7734 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1481,Z5140,Z1481,Z1481⟩,⟨Z2347,Z5777,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4514,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1750,(R (R Z5363 u22 22) u86 86),Z1750,Z1750⟩,⟨(R u49 Z2549 49),(R (R Z6018 u68 68) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3293 127),Z7030,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,(R (R Z7262 u82 82) u116 116),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4913 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 Z1967 110),(R (R Z5535 u26 26) u106 106),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u127 Z2841 127),Z6564,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z256,Z3725,Z7482,Z256⟩,⟨Z1282,(R (R Z5036 u76 76) u106 106),Z1282,Z1282⟩,⟨Z2240,Z5679,Z2240,Z2240⟩,⟨(R u63 Z3024 63),(R (R Z6759 u68 68) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,Z7761,(R u65 Z447 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5185,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u110 (R Z2400 u106 106) 110),Z5815,(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,⟨(R u110 Z3211 110),Z6899,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z676,Z4694,Z676,Z676⟩,⟨Z1796,(R (R Z5379 u22 22) u86 86),Z1796,Z1796⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6090 u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3327,(R Z7067 u83 83),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R (R (R Z7300 u40 40) u83 83) u104 104),(R u1 Z45 1)⟩,⟨Z1023,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z1023,Z1023⟩,⟨Z2029,(R Z5554 u26 26),Z2029,Z2029⟩,⟨(R u88 Z2889 88),Z6628,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z291,Z3767,(R (R Z7616 u40 40) u104 104),Z291⟩,⟨Z1355,(R (R Z5076 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2256,Z5723,Z2256,Z2256⟩,⟨Z3082,(R (R Z6815 u68 68) u116 116),Z3082,Z3082⟩⟩,⟨⟨Z491,(R (R Z4125 u22 22) u86 86),(R Z7795 u116 116),Z491⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5330 u22 22) u26 26) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u110 Z2493 110),(R Z5847 u106 106),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u63 Z3235 63),(R Z6931 u83 83),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z711,(R (R Z4784 u22 22) u86 86),Z711,Z711⟩,⟨Z1822,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2707 49),(R Z6190 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3393,Z7136,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z148,Z3645,(R Z7361 u83 83),Z148⟩,⟨Z1142,(R (R Z4974 u26 26) u76 76),Z1142,Z1142⟩,⟨Z2135,(R Z5576 u26 26),Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6666,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,Z7703,(R u79 Z328 79)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5106 u26 26),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5745,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3125 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4274 u22 22) u86 86),(R (R Z7826 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R Z5346 u22 22) u86 86),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2532 113),(R Z5943 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),(R Z6998 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4815 u26 26),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R (R Z5416 u22 22) u86 86),Z1871,Z1871⟩,⟨Z2764,(R Z6288 u83 83),Z2764,Z2764⟩,⟨Z3446,Z7166,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),Z4874,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1931,(R Z5510 u26 26),Z1931,Z1931⟩,⟨Z2806,(R Z6522 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3704,(R (R Z7454 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1251,(R (R Z5014 u76 76) u106 106),Z1251,Z1251⟩,⟨Z2214,(R Z5633 u106 106),Z2214,Z2214⟩,⟨Z3004,(R Z6737 u68 68),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z411 1),Z3869,Z7742,(R u1 Z411 1)⟩,⟨Z1494,Z5144,Z1494,Z1494⟩,⟨(R u110 Z2382 110),Z5791,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3184,(R Z6877 u68 68),Z3184,Z3184⟩⟩,⟨⟨Z643,Z4543,Z643,Z643⟩,⟨(R Z1759 u106 106),(R (R Z5367 u22 22) u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2573 113),Z6030,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3298 127),(R Z7043 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7271 u82 82),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4917 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1973 u104 104),(R Z5539 u26 26),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z6575 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3733,(R (R Z7590 u40 40) u104 104),(R Z268 u22 22)⟩,⟨Z1287,(R (R Z5040 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2244,(R Z5692 u106 106),Z2244,Z2244⟩,⟨(R u127 Z3045 127),(R (R Z6771 u68 68) u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4007,Z7768,Z455⟩,⟨Z1532,(R (R (R Z5313 u22 22) u26 26) u86 86),Z1532,Z1532⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5819 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3215 110),(R Z6907 u82 82),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z688,(R Z4733 u76 76),Z688,Z688⟩,⟨Z1800,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1800,Z1800⟩,⟨Z2658,(R Z6108 u83 83),Z2658,Z2658⟩,⟨Z3351,Z7102,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3617,(R Z7343 u83 83),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1046 u22 22),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2104,(R (R Z5559 u26 26) u106 106),Z2104,Z2104⟩,⟨(R u49 Z2917 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3774,(R Z7630 u116 116),(R Z297 u86 86)⟩,⟨(R Z1366 u28 28),(R (R Z5080 u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2260,Z5729,Z2260,Z2260⟩,⟨(R Z3095 u28 28),(R (R (R Z6832 u40 40) u68 68) u104 104),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4146,(R (R Z7801 u40 40) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5334 u22 22) u26 26) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),(R Z5852 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4788 u22 22) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1832,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1832,Z1832⟩,⟨(R u113 Z2732 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3399,(R Z7149 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3661,(R (R (R Z7377 u40 40) u83 83) u104 104),(R Z162 u20 20)⟩,⟨(R Z1154 u24 24),(R Z4980 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2144,(R Z5583 u26 26),Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R Z6706 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7711,(R u79 Z341 79)⟩,⟨Z1452,(R Z5112 u26 26),Z1452,Z1452⟩,⟨Z2295,Z5749,Z2295,Z2295⟩,⟨(R u63 Z3137 63),(R Z6855 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z567,(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z7834 u116 116),Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5351 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R Z7006 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4819 u26 26) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,(R Z5421 u26 26),Z1892,Z1892⟩,⟨(R Z2776 u22 22),(R (R Z6322 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3455,(R (R Z7177 u82 82) u83 83),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R Z4887 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5521 u26 26),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u63 Z2815 63),(R (R Z6542 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,Z7463,(R u65 Z232 65)⟩,⟨(R Z1259 u26 26),(R Z5020 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2223,Z5653,Z2223,Z2223⟩,⟨Z3013,(R Z6742 u68 68),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z423 1),Z3876,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u1 Z423 1)⟩,⟨Z1499,(R Z5150 u106 106),Z1499,Z1499⟩,⟨(R u110 Z2389 110),(R Z5800 u106 106),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3192,(R Z6885 u83 83),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z648 79),(R Z4562 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1763 u106 106),(R (R Z5371 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2595 49),Z6050,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,(R Z7052 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z37 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z4937 u22 22) u76 76) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2002 u40 40),(R Z5545 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,(R (R Z6604 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R Z272 u22 22),Z3758,(R (R Z7598 u40 40) u104 104),(R Z272 u22 22)⟩,⟨Z1320,(R Z5046 u76 76),Z1320,Z1320⟩,⟨Z2248,Z5707,Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R (R Z6777 u68 68) u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z466,(R (R (R Z4059 u22 22) u76 76) u86 86),(R (R (R Z7779 u40 40) u104 104) u116 116),Z466⟩,⟨Z1539,(R (R Z5318 u22 22) u86 86),Z1539,Z1539⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5829,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3220 110),(R (R Z6914 u82 82) u116 116),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4742 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1812,(R (R Z5387 u22 22) u86 86),Z1812,Z1812⟩,⟨(R Z2670 u20 20),Z6138,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3359,Z7123,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R (R Z7350 u83 83) u116 116),(R u1 Z91 1)⟩,⟨Z1069,(R Z4955 u76 76),Z1069,Z1069⟩,⟨Z2109,(R (R Z5566 u26 26) u106 106),Z2109,Z2109⟩,⟨(R u49 Z2927 49),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3799,Z7691,(R u15 Z302 15)⟩,⟨(R Z1393 u83 83),(R (R Z5084 u22 22) u86 86),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2264,(R Z5734 u106 106),Z2264,Z2264⟩,⟨(R u92 Z3101 92),(R Z6838 u68 68),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4257 u22 22) u26 26) u86 86),Z7811,(R u15 Z513 15)⟩,⟨Z1606,(R (R (R Z5338 u22 22) u26 26) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z5862,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),(R (R Z6985 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1839 u40 40),(R (R Z5406 u22 22) u86 86),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2743 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3418,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3671,(R (R (R Z7382 u40 40) u83 83) u104 104),(R Z166 u20 20)⟩,⟨(R Z1181 u83 83),(R Z5000 u76 76),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2151,Z5599,Z2151,Z2151⟩,⟨Z2968,(R Z6718 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z349,Z3843,(R (R Z7716 u40 40) u104 104),Z349⟩,⟨Z1456,Z5123,Z1456,Z1456⟩,⟨(R Z2319 u46 46),Z5757,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3151 127),(R Z6861 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u28 28),(R (R Z4302 u22 22) u86 86),Z7842,(R Z588 u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5355 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R Z5992 u68 68),Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R (R Z7017 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4823 u26 26),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R Z5426 u26 26),Z1897,Z1897⟩,⟨Z2781,Z6330,Z2781,Z2781⟩,⟨Z3463,(R (R Z7183 u82 82) u83 83),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R Z7255 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R Z4908 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1957,(R Z5528 u26 26),Z1957,Z1957⟩,⟨Z2829,Z6550,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R (R Z7472 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1268,(R Z5027 u76 76),Z1268,Z1268⟩,⟨Z2230,Z5668,Z2230,Z2230⟩,⟨(R Z3017 u106 106),(R Z6747 u68 68),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R Z7756 u116 116),(R u65 Z437 65)⟩,⟨Z1510,Z5170,Z1510,Z1510⟩,⟨(R u110 (R Z2396 u106 106) 110),Z5806,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨(R Z3201 u46 46),(R (R Z6894 u40 40) u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z659 79),Z4586,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1787,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2609 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3323,(R Z7062 u83 83),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z7285 u82 82),(R u1 Z41 1)⟩,⟨Z937,(R (R (R Z4941 u22 22) u76 76) u86 86),Z937,Z937⟩,⟨(R Z2024 u104 104),(R Z5550 u26 26),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6618 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z282,Z3762,(R Z7609 u116 116),Z282⟩,⟨(R u92 Z1327 92),(R Z5056 u76 76),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2252,Z5714,Z2252,Z2252⟩,⟨(R u127 Z3063 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4102 u76 76),(R Z7788 u116 116),(R Z482 u26 26)⟩,⟨(R Z1548 u86 86),(R (R Z5326 u22 22) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2477 u46 46),(R Z5839 u106 106),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3225,(R Z6923 u83 83),Z3225,Z3225⟩⟩,⟨⟨Z705,(R (R Z4752 u22 22) u86 86),Z705,Z705⟩,⟨Z1817,(R (R Z5393 u22 22) u86 86),Z1817,Z1817⟩,⟨Z2700,Z6146,Z2700,Z2700⟩,⟨Z3375,Z7131,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z7356 u83 83),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R (R Z4970 u26 26) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2130 u106 106),(R (R Z5571 u26 26) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3813,Z7696,(R u15 Z315 15)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5091,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2276,Z5740,Z2276,Z2276⟩,⟨(R u92 Z3113 92),(R Z6843 u68 68),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4266 u22 22) u86 86),(R (R Z7821 u40 40) u104 104),(R u15 Z524 15)⟩,⟨(R Z1630 u24 24),(R (R Z5342 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2527 113),Z5903,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z6991,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4796 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z5412 u22 22) u86 86),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2753,(R Z6260 u83 83),Z2753,Z2753⟩,⟨Z3434,(R Z7160 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3682,(R Z7391 u83 83),(R u1 Z199 1)⟩,⟨(R u88 Z1216 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2158 u46 46),Z5605,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2988 u26 26),(R (R (R Z6724 u40 40) u68 68) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z374 u24 24),Z3854,(R Z7724 u116 116),(R Z374 u24 24)⟩,⟨Z1471,(R Z5131 u106 106),Z1471,Z1471⟩,⟨(R u110 Z2329 110),(R Z5769 u106 106),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3162 127),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R (R Z4393 u26 26) u106 106),(R Z7852 u116 116),Z618⟩,⟨Z1733,(R (R Z5359 u22 22) u86 86),Z1733,Z1733⟩,⟨(R u49 Z2545 49),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),Z7022,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4855,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R Z5457 u106 106),Z1911,Z1911⟩,⟨Z2791,Z6412,Z2791,Z2791⟩,⟨Z3488,(R Z7197 u82 82),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R (R Z7224 u82 82) u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),(R Z4869 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z5474 u106 106),Z1923,Z1923⟩,⟨(R Z2803 u86 86),(R (R Z6505 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3697,(R (R Z7437 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5010 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2210,Z5613,Z2210,Z2210⟩,⟨Z2995,(R (R Z6731 u68 68) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3864,Z7736,(R (R Z401 u68 68) u104 104)⟩,⟨Z1482,(R Z5141 u106 106),Z1482,Z1482⟩,⟨(R u110 Z2376 110),Z5779,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3175,(R Z6873 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),(R Z4526 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1751,(R (R Z5364 u22 22) u86 86),Z1751,Z1751⟩,⟨(R u49 Z2550 49),(R Z6022 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),(R Z7034 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,(R Z7263 u82 82),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4914 u76 76) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 Z1968 110),(R Z5536 u26 26),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z2846 127),Z6566,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z258,Z3726,(R Z7487 u116 116),Z258⟩,⟨Z1283,(R (R Z5037 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2241,(R Z5688 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3025 63),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3886,Z7762,(R u65 Z449 65)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5187,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5816,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3212,Z6900,Z3212,Z3212⟩⟩,⟨⟨Z677,Z4710,Z677,Z677⟩,⟨Z1797,(R (R Z5380 u22 22) u86 86),Z1797,Z1797⟩,⟨Z2652,Z6094,Z2652,Z2652⟩,⟨Z3328,(R (R Z7075 u40 40) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R Z7302 u83 83),(R u65 Z66 65)⟩,⟨Z1037,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1037,Z1037⟩,⟨Z2083,(R Z5555 u26 26),Z2083,Z2083⟩,⟨(R u88 Z2900 88),(R (R Z6630 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z294 u86 86),Z3769,(R (R Z7617 u40 40) u104 104),(R Z294 u86 86)⟩,⟨Z1356,(R (R Z5077 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2257,Z5724,Z2257,Z2257⟩,⟨Z3085,(R Z6816 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z502,(R (R Z4126 u22 22) u86 86),(R (R Z7797 u40 40) u104 104),Z502⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5331 u22 22) u26 26) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2499,(R Z5848 u106 106),Z2499,Z2499⟩,⟨(R u63 Z3237 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u110 Z712 110),(R (R (R Z4785 u22 22) u26 26) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1826,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1826,Z1826⟩,⟨(R u49 Z2719 49),(R Z6194 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3394,(R (R Z7138 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z150,Z3649,(R (R (R Z7363 u40 40) u83 83) u104 104),Z150⟩,⟨Z1145,(R (R Z4975 u26 26) u76 76),Z1145,Z1145⟩,⟨Z2138,(R Z5577 u26 26),Z2138,Z2138⟩,⟨(R u113 Z2953 113),Z6668,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R (R Z7705 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5108 u26 26) u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5746,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3126 63),(R Z6851 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4276 u22 22) u86 86),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u79 Z556 79)⟩,⟨(R u88 Z1652 88),(R (R Z5348 u22 22) u86 86),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2533 113),Z5947,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),Z7000,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4816 u26 26),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1873,(R (R Z5417 u22 22) u86 86),Z1873,Z1873⟩,⟨Z2767,(R Z6292 u83 83),Z2767,Z2767⟩,⟨Z3451,(R Z7170 u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R Z7243 u82 82),(R u1 Z14 1)⟩,⟨(R u15 Z765 15),Z4875,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1934,(R (R Z5514 u26 26) u106 106),Z1934,Z1934⟩,⟨(R u63 Z2808 63),Z6538,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3706,(R Z7458 u116 116),(R u65 Z225 65)⟩,⟨Z1254,(R Z5015 u76 76),Z1254,Z1254⟩,⟨Z2217,(R Z5636 u106 106),Z2217,Z2217⟩,⟨Z3006,(R Z6738 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R Z7745 u116 116),(R u1 Z414 1)⟩,⟨Z1495,Z5145,Z1495,Z1495⟩,⟨(R u110 Z2383 110),Z5792,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3186,(R (R Z6881 u68 68) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z645 79),Z4546,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1760 u106 106),(R (R Z5368 u22 22) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2575 113),(R Z6036 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z34 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4918 u76 76),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1977,(R Z5541 u26 26),Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z6601 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z269,Z3735,Z7591,Z269⟩,⟨(R u92 Z1315 92),(R (R Z5041 u76 76) u106 106),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2245,Z5700,Z2245,Z2245⟩,⟨(R u127 Z3049 127),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,(R Z4050 u76 76),(R (R Z7769 u40 40) u104 104),Z459⟩,⟨Z1533,(R (R Z5315 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5821 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u110 Z3217 110),(R Z6908 u82 82),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z692,(R (R (R Z4735 u22 22) u76 76) u86 86),Z692,Z692⟩,⟨Z1801,(R (R Z5384 u22 22) u86 86),Z1801,Z1801⟩,⟨Z2659,Z6110,Z2659,Z2659⟩,⟨Z3352,Z7105,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7344 u83 83),Z88⟩,⟨(R Z1048 u22 22),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2105,(R Z5561 u26 26),Z2105,Z2105⟩,⟨(R u49 Z2920 49),(R (R Z6636 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3793,Z7688,(R Z298 u86 86)⟩,⟨(R u92 Z1370 92),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2261,Z5730,Z2261,Z2261⟩,⟨(R Z3096 u28 28),(R Z6834 u68 68),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z510 u106 106),Z4150,(R (R Z7802 u40 40) u104 104),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5335 u22 22) u26 26) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z5853,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z6966,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4789 u22 22) u86 86),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1833,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1833,Z1833⟩,⟨(R u113 Z2733 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3412,Z7150,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z163,Z3665,(R (R (R Z7378 u40 40) u83 83) u104 104),Z163⟩,⟨(R u88 Z1158 88),(R (R Z4984 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2145,(R Z5591 u106 106),Z2145,Z2145⟩,⟨Z2961,Z6710,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R (R Z7712 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1453,Z5116,Z1453,Z1453⟩,⟨Z2313,Z5750,Z2313,Z2313⟩,⟨(R u63 Z3139 63),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z576,(R (R Z4290 u22 22) u86 86),Z7835,Z576⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5352 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z5968 u68 68) u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),Z7007,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4820 u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,(R Z5422 u26 26),Z1893,Z1893⟩,⟨(R Z2777 u22 22),(R (R Z6323 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3456,(R (R Z7178 u82 82) u83 83),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R Z7251 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R Z4888 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5522 u26 26),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u63 Z2821 63),(R (R Z6543 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3715,(R (R Z7468 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R Z1260 u26 26),(R Z5021 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2224,(R Z5656 u106 106),Z2224,Z2224⟩,⟨(R Z3014 u106 106),(R Z6743 u68 68),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3878,(R (R Z7752 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1500,Z5153,Z1500,Z1500⟩,⟨(R u110 Z2390 110),(R Z5801 u106 106),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3195,Z6888,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4570,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,(R (R Z5372 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2596 49),Z6062,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3318,(R Z7055 u83 83),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z38 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2015,(R Z5546 u26 26),Z2015,Z2015⟩,⟨Z2870,Z6608,Z2870,Z2870⟩⟩,⟨⟨(R Z273 u22 22),Z3759,Z7603,(R Z273 u22 22)⟩,⟨Z1321,(R Z5051 u76 76),Z1321,Z1321⟩,⟨Z2249,Z5708,Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R Z6785 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z472,(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R Z7780 u40 40) u104 104),Z472⟩,⟨Z1542,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1542,Z1542⟩,⟨Z2454,Z5832,Z2454,Z2454⟩,⟨Z3221,(R Z6915 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R Z696 u46 46),(R Z4743 u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1813,(R (R Z5388 u22 22) u86 86),Z1813,Z1813⟩,⟨(R Z2671 u20 20),(R (R Z6142 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3366,Z7127,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R Z7351 u83 83),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),(R (R Z4967 u26 26) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2121,(R (R Z5567 u26 26) u106 106),Z2121,Z2121⟩,⟨(R u49 Z2929 49),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,Z7692,(R u15 Z308 15)⟩,⟨(R u92 Z1421 92),(R (R Z5085 u22 22) u86 86),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2265,(R Z5735 u106 106),Z2265,Z2265⟩,⟨(R u92 Z3107 92),(R Z6839 u68 68),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4258 u22 22) u26 26) u86 86),(R Z7816 u116 116),(R u15 Z517 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z5339 u22 22) u26 26) u86 86),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2524 49),Z5869,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),Z6987,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4793 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1846,(R (R Z5407 u22 22) u86 86),Z1846,Z1846⟩,⟨(R u113 Z2744 113),(R Z6228 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3420,(R (R Z7156 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3672,(R Z7387 u83 83),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5001 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2152,(R Z5601 u106 106),Z2152,Z2152⟩,⟨Z2977,(R Z6721 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z353,Z3847,(R (R Z7717 u40 40) u104 104),Z353⟩,⟨Z1464,Z5124,Z1464,Z1464⟩,⟨(R u110 Z2326 110),Z5759,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3152 127),(R Z6862 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4306 u22 22) u86 86),(R Z7846 u116 116),(R Z589 u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R Z5998 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4840,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,(R Z5427 u26 26),Z1900,Z1900⟩,⟨Z2782,Z6342,Z2782,Z2782⟩,⟨Z3464,(R (R Z7186 u82 82) u83 83),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7256 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z794 79),(R Z4909 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u110 Z1958 110),(R Z5529 u26 26),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u127 Z2834 127),Z6552,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z247,Z3721,(R (R Z7473 u40 40) u104 104),Z247⟩,⟨Z1273,(R Z5032 u76 76),Z1273,Z1273⟩,⟨Z2236,Z5674,Z2236,Z2236⟩,⟨Z3018,(R (R Z6753 u68 68) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z3882,Z7757,(R u65 Z440 65)⟩,⟨Z1516,(R Z5176 u106 106),Z1516,Z1516⟩,⟨(R u110 (R Z2397 u106 106) 110),Z5809,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R Z3203 u46 46),Z6895,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z660 79),Z4610,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,(R (R Z5376 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u49 Z2610 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,(R Z7063 u83 83),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R (R Z7290 u82 82) u116 116),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2025 u104 104),(R Z5551 u26 26),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6622,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z284,Z3763,(R (R Z7612 u40 40) u104 104),Z284⟩,⟨(R u92 Z1330 92),(R (R Z5073 u22 22) u86 86),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2253,Z5715,Z2253,Z2253⟩,⟨Z3068,(R Z6791 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R Z483 u26 26),(R Z4114 u76 76),Z7789,(R Z483 u26 26)⟩,⟨(R Z1550 u86 86),(R (R (R Z5327 u22 22) u26 26) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5841 u106 106),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3232 63),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4754 u26 26),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1818,(R (R Z5394 u22 22) u86 86),Z1818,Z1818⟩,⟨(R u49 Z2701 49),(R Z6158 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3378,Z7132,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R Z7357 u83 83),(R u65 Z129 65)⟩,⟨Z1075,(R (R Z4971 u26 26) u76 76),Z1075,Z1075⟩,⟨(R Z2131 u106 106),(R Z5572 u26 26),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3814,(R (R Z7698 u40 40) u104 104),(R u15 Z317 15)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5102 u26 26),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2285,Z5741,Z2285,Z2285⟩,⟨(R u92 Z3116 92),(R (R Z6845 u68 68) u116 116),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4267 u22 22) u86 86),(R (R Z7822 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5343 u22 22) u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2529 113),Z5915,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4797 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5413 u22 22) u86 86),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2755,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2755,Z2755⟩,⟨Z3436,Z7162,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3683,(R (R Z7395 u83 83) u116 116),(R u1 Z200 1)⟩,⟨(R u88 Z1217 88),(R Z5006 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2159 u46 46),Z5606,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2989 u26 26),(R Z6726 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3858,Z7726,(R (R Z377 u24 24) u40 40)⟩,⟨Z1478,Z5136,Z1478,Z1478⟩,⟨(R u110 Z2330 110),(R Z5770 u106 106),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3163 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4454,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1735,(R (R Z5360 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u49 Z2546 49),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),Z7026,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4856,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,Z5460,Z1918,Z1918⟩,⟨Z2793,(R (R Z6422 u40 40) u104 104),Z2793,Z2793⟩,⟨Z3489,(R Z7216 u82 82),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39400 ok39400)
