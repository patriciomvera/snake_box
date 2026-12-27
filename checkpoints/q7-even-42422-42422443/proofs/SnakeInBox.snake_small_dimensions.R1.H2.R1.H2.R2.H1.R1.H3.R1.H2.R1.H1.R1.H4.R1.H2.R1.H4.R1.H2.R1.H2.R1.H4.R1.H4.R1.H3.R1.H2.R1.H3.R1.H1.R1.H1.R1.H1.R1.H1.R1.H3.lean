import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 57349) (lf 57349)) (node (lf 1826971) (lf 136352864600136) (lf 1826971) (lf 1826971)) (node (lf 57730333745223) (lf 1062972118746890278) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 8117513229723985657876) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960827576452) (lf 3227975) (lf 109960827576452) (lf 109960827576452)) (node (lf 25841409253391) (lf 136352864600136) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 1004423676336767044) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399416012) (lf 891803990382575654) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 18143082815497) (lf 3506553) (lf 18143082815497) (lf 18143082815497)) (node (lf 101716973625493) (lf 7896125303430559924288) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 7231862342004387381256) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 7305793459875714990136) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573015638220111880) (lf 7084369465202851627036) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 35738222026805) (lf 1004410478438940684) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057693) (lf 909804095509331980) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 8707836088069808390212) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 2483101701) (lf 2483101701)) (node (lf 6510092321) (lf 138555109113976) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 14966734898) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 7231952429390097743908) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11476787339) (lf 3227987) (lf 11476787339) (lf 11476787339)) (node (lf 12886327440) (lf 131956428636256) (lf 12886327440) (lf 12886327440)) (node (lf 6107586579) (lf 1062972120894373958) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 7231952432688632627242) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570256915) (lf 85771570872336) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 8265105227498765598796) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 882780298319200264) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872528070710259286072) (lf 12348883000) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14698127515) (lf 8043744272225569259548) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 1062972117002059788) (lf 516155) (lf 516155)) (node (lf 1135030266232520908) (lf 115458116829196) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2023615) (lf 8117540281008563880010) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 13221666949) (lf 13221666949)) (node (lf 15302172804) (lf 119858847760436) (lf 15302172804) (lf 15302172804)) (node (lf 981897982156300426) (lf 12348809272) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742763) (lf 7969876235535350530084) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 3375457) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920813158069854226) (lf 7896044232040197341236) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 6241853509) (lf 14967079004) (lf 6241853509) (lf 6241853509)) (node (lf 8255332403) (lf 11409358890) (lf 8255332403) (lf 8255332403))) (node (node (lf 237589) (lf 95667980976156) (lf 237589) (lf 237589)) (node (lf 8120639543) (lf 1004392885984198664) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357895706) (lf 120955406614536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1062958370958917692) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127537679366701088780) (lf 1966192) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 860285396368900132) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 738671709728833556) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249050865) (lf 990907373722501202) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3244349) (lf 13355835527) (lf 13355835527)) (node (lf 126456052375686) (lf 131953878499386) (lf 126456052375686) (lf 126456052375686)) (node (lf 130305886871749) (lf 118760074313788) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 8117513238520078680100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301739535) (lf 3178861) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579221) (lf 8265105214304626065460) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 129755190755432) (lf 135804250415303) (lf 135804250415303)) (node (lf 16711983285) (lf 108863597101106) (lf 16711983285) (lf 16711983285))) (node (node (lf 12282159251) (lf 105563585773596) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 1004418174752014344) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 7453223273088327909388) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 891820485338775620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489035404) (lf 113261912113206) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118211393167559) (lf 972882533879054372) (lf 118211393167559) (lf 118211393167559)) (node (lf 1594336947366314084) (lf 972858889278554132) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3277083) (lf 155659) (lf 155659)) (node (lf 1564815) (lf 123158993305676) (lf 1564815) (lf 1564815)) (node (lf 48933166948361) (lf 12819185706) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 972858890352525332) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 3162443) (lf 2885787659) (lf 2885787659)) (node (lf 11745452199) (lf 119860458373196) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717255) (lf 1004413780866187334) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211047) (lf 107763280150566) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971768328) (lf 3391869) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 828761849185206420) (lf 9150503900445091135552) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973401673) (lf 91268592222216) (lf 5973401673) (lf 5973401673)) (node (lf 16577880247) (lf 7969876246530466807864) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028833030733832) (lf 8265006121918684200988) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 68723570860085) (lf 12818939916) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718491165) (lf 7453367388276404027404) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 111063962566726) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 4630618117) (lf 4630618117)) (node (lf 12953329809) (lf 109962840309806) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063703115) (lf 990896933328093234) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 66528037642341) (lf 828752498369429540) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624500363) (lf 3391829) (lf 13624500363) (lf 13624500363)) (node (lf 131954281660560) (lf 138555109113976) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605092909203) (lf 1004418179181199434) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129856946281) (lf 11408998442) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 112159850332176) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 9150593979034708475980) (lf 135801968418967) (lf 135801968418967)) (node (lf 1117015867454570696) (lf 7305793433487435923464) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130777) (lf 8117540271112959230008) (lf 16712130777) (lf 16712130777))) (node (node (lf 14698111115) (lf 9298167905236374257692) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 1004403881905946644) (lf 1564859) (lf 1564859)) (node (lf 1135030266232406172) (lf 129751768203276) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105473) (lf 118761349382226) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3227955) (lf 1006706695) (lf 1006706695)) (node (lf 30239724199943) (lf 138550545711156) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679437) (lf 990896933730746424) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 108862657576996) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 3490145) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617462112403) (lf 7896071253637961613364) (lf 100617462112403) (lf 100617462112403)) (node (lf 1531274456747098180) (lf 15838576703) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 1990867) (lf 972870984980430890) (lf 1990867) (lf 1990867))) (node (node (lf 99516339626131) (lf 105563585773596) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705081) (lf 1004400582565707784) (lf 8120705081) (lf 8120705081)) (node (lf 138003542139083) (lf 8117513223126915891208) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 14093533244) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 112161863598126) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358017413317) (lf 105014366797860) (lf 125358017413317) (lf 125358017413317)) (node (lf 141302345474265) (lf 765693307493105684) (lf 141302345474265) (lf 141302345474265)) (lf 17249018081))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966965370923) (lf 117660629778496) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 130305886871693) (lf 12818645052) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 990882084955062308) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9731956875) (lf 3342701) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286629) (lf 7527109351664846848054) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 630578718649188360) (lf 118211661586583) (lf 118211661586583)) (node (lf 138555110080692) (lf 120958225186866) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 14429905047) (lf 119857237147676) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232299) (lf 1062954524547579912) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555816989) (lf 7305658327697637818380) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 8707773037675025088580) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 109963645616186) (lf 221207) (lf 221207)) (node (lf 118210990497927) (lf 105014367158308) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 7748515297854340235284) (lf 1925351) (lf 1925351)) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 2214830097) (lf 123159664394326) (lf 2214830097) (lf 2214830097)) (node (lf 110514274869385) (lf 122607492366386) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 7305658340891777351716) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885902347) (lf 3359055) (lf 2885902347) (lf 2885902347)) (node (lf 16040452263) (lf 138552156323916) (lf 16040452263) (lf 16040452263)) (node (lf 999912930287337614) (lf 945864786217418822) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 111061815083046) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 8265060189303468556360) (lf 30239992635415) (lf 30239992635415)) (node (lf 794713) (lf 801715504489578504) (lf 794713) (lf 794713)) (node (lf 9150697582724241866934) (lf 108863999754296) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959660571) (lf 8265042150715703230492) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 1004418175020449804) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 8707745985290935238668) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 13288407110) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 138550143057966) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 122607895019576) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040712) (lf 11006345252) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42332338626571) (lf 3424599) (lf 42332338626571) (lf 42332338626571)) (node (lf 63225610018867) (lf 6863008549512073887796) (lf 63225610018867) (lf 63225610018867)) (node (lf 133055538421906) (lf 14094426194) (lf 133055538421906) (lf 133055538421906)) (node (lf 1657395039200723052) (lf 8117450191423830261802) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013756563) (lf 105562780467216) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 8265123247394833252438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570696) (lf 8707745983091911983112) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018041) (lf 909834881834975292) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944730714125) (lf 1523770) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806208975238779568160) (lf 891817739512496148) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778327) (lf 8707854071681992327180) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 120960775323736) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 1324114368627269638) (lf 117659958689846) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 59929625469003) (lf 122608700391484) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943819) (lf 7969903257133114802212) (lf 16040943819) (lf 16040943819))) (node (node (lf 7526974222789667537028) (lf 3195235) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837769598330101906) (lf 7527172400960118521908) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 48934106587207) (lf 972892974609006674) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315731) (lf 7969822200036403380274) (lf 16846315731) (lf 16846315731))) (node (node (lf 98966516703378) (lf 119857237147676) (lf 98966516703378) (lf 98966516703378)) (node (lf 136902151184567) (lf 891817738707189768) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 6051198665889813790732) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 15838576700) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 105565196386356) (lf 121506840682645) (lf 121506840682645)) (node (lf 125358017388676) (lf 891817740586237988) (lf 125358017388676) (lf 125358017388676)) (node (lf 9445746397716005191840) (lf 828743699323617300) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17248821441))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 136352327729216) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306960629901) (lf 1004413780731969604) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 7231925408891845099558) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222795) (lf 3457393) (lf 11745222795) (lf 11745222795)) (node (lf 11363464596172608782356) (lf 8265060179407863906358) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076798002144061571222) (lf 6051198663690790535176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 8117540267814424346674) (lf 2023543) (lf 2023543))) (node (node (lf 3825393673) (lf 138548935098396) (lf 3825393673) (lf 3825393673)) (node (lf 102816351084699) (lf 1004393985764278284) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605901) (lf 828739301277106188) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067180253) (lf 13154189380) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319067) (lf 112163071557696) (lf 1319067) (lf 1319067)) (node (lf 963883583378350214) (lf 1004411579695415334) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1876069) (lf 8707745989688981749780) (lf 1876069) (lf 1876069)) (lf 3195149)))) (node (node (node (node (lf 80273610948740) (lf 3440927) (lf 80273610948740) (lf 80273610948740)) (node (lf 532513) (lf 131956428636256) (lf 532513) (lf 532513)) (node (lf 110514207752328) (lf 1004411580500721714) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911015) (lf 7969759141945038684196) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3490127) (lf 9597722763) (lf 9597722763)) (node (lf 12953444497) (lf 136353804124246) (lf 12953444497) (lf 12953444497)) (node (lf 1728595) (lf 990900782491205702) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 11140923430) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 8265123239698251857992) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 7231952413996934955016) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926621024345) (lf 8707773031077955321912) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 85232590957988797898440714) (lf 9298077833243826683932) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11658900734477227950108) (lf 1004423672578670604) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 139103322218701) (lf 111060070252556) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056415) (lf 118760812511306) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 10000375941) (lf 10000375941)) (node (lf 1315106070263537668) (lf 109963242962996) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 129206375243915) (lf 1004411580903374904) (lf 129206375243915) (lf 129206375243915)) (node (lf 1925227) (lf 1062939679261163556) (lf 1925227) (lf 1925227))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 63225610002451) (lf 7896026217641687826484) (lf 63225610002451) (lf 63225610002451)) (node (lf 5973368853) (lf 14496292952) (lf 5973368853) (lf 5973368853)) (node (lf 17248952557) (lf 111062083518506) (lf 17248952557) (lf 17248952557))) (node (node (lf 1220629) (lf 136349106503696) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1826879) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626072694859) (lf 111059801817096) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 990899676335603772) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 1687630) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705568800) (lf 14966489108) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827031) (lf 90169885884436) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 129757136912476) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 127005338427527) (lf 112162668904506) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458639373) (lf 778300) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 120957285662756) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095555379332) (lf 3228009) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1089973376620322962) (lf 8265042163909842763828) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103367511432038939215052822) (lf 115455701016658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712097973) (lf 97863514685490) (lf 16712097973) (lf 16712097973))) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 9127583752) (lf 136351858475188) (lf 136351858475188)) (node (lf 8191345281055680184474) (lf 7969660049559096819724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 118754235842620) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117288054694580748428) (lf 123157382692916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027664488512367419398) (lf 11006631972) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 876645) (lf 7969822183543728963604) (lf 876645) (lf 876645)) (lf 3195139))) (node (node (node (lf 900799099506311300) (lf 3293509) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128654538793098) (lf 117661166649416) (lf 128654538793098) (lf 128654538793098)) (node (lf 1062970472097464460) (lf 14966882372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 101166210285606) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892968591) (lf 3252619) (lf 13892968591) (lf 13892968591)) (node (lf 12416622771) (lf 8265042167208377647162) (lf 12416622771) (lf 12416622771)) (node (lf 6510288983) (lf 7969660047360073564168) (lf 6510288983) (lf 6510288983)) (node (lf 7986896983) (lf 972878680487854136) (lf 7986896983) (lf 7986896983))) (node (node (lf 5972860937) (lf 7379508363183486566428) (lf 5972860937) (lf 5972860937)) (node (lf 855786745484361882) (lf 860288693293219852) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 7969822179145682452492) (lf 8389402717) (lf 8389402717)) (node (lf 16980484317) (lf 945863680867319876) (lf 16980484317) (lf 16980484317))) (node (node (lf 1826977) (lf 138551351017536) (lf 1826977) (lf 1826977)) (node (lf 1646665) (lf 14966636582) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 120956211920916) (lf 7315693637) (lf 7315693637)) (lf 3375377))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 90117) (lf 90117)) (node (lf 1237135) (lf 138551887888456) (lf 1237135) (lf 1237135)) (node (lf 48933166964745) (lf 860288695306485802) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 945837292588253204) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3260743) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 138551887888456) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 107764958167108) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930598604) (lf 11140562982) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1224988445433233416) (lf 3539321) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12416622757) (lf 8043699256020504772672) (lf 12416622757) (lf 12416622757)) (node (lf 66526963769431) (lf 90169080578056) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 7453367412465659838520) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573028833030750228) (lf 7527109337371195686940) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 35738222026781) (lf 1004411577950584844) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369933) (lf 9395732492) (lf 8389369933) (lf 8389369933)) (node (lf 1007735) (lf 990899677141106756) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (node (lf 10805813393) (lf 98967723868206) (lf 10805813393) (lf 10805813393)) (node (lf 50033081294923) (lf 945860937054306354) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642343) (lf 101166076067876) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3293523) (lf 13624270987) (lf 13624270987)) (node (lf 16107700398) (lf 136354475212896) (lf 16107700398) (lf 16107700398)) (node (lf 63227757748243) (lf 13557555274) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040714415) (lf 101166478721066) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 7084252365015470014480) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669463) (lf 9150548943038434689100) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930391) (lf 9127297032) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543862660726840) (lf 129754720993336) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550627475) (lf 8265105201110486532124) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 860277698713649172) (lf 516151) (lf 516151)) (node (lf 1008927827197264028) (lf 118756651761676) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1958111) (lf 972888577166475338) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 13221798021) (lf 13221798021)) (node (lf 125356406513796) (lf 123157382692916) (lf 125356406513796) (lf 125356406513796)) (node (lf 1053955576194228362) (lf 14966784056) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8255266891) (lf 8117450188125295378468) (lf 8255266891) (lf 8255266891))) (node (node (lf 112709673787531) (lf 3408225) (lf 112709673787531) (lf 112709673787531)) (node (lf 11289920815357093109778) (lf 8264979113515059462196) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 6241853461) (lf 1564776) (lf 6241853461) (lf 6241853461)) (node (lf 7718199347) (lf 129753781469226) (lf 7718199347) (lf 7718199347))) (node (node (lf 172037) (lf 98966515908636) (lf 172037) (lf 172037)) (node (lf 4362543157) (lf 1004393985495842824) (lf 4362543157) (lf 4362543157)) (node (lf 121510733439179) (lf 9127657480) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266875) (lf 13556596796) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663781805736280084) (lf 2031736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5167980613) (lf 1004400584444756004) (lf 5167980613) (lf 5167980613)) (node (lf 106390194929471084095537184) (lf 91269397528596) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050849) (lf 990910672257384536) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3277117) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531652230) (lf 138550948364346) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 122610042732604) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314408036) (lf 8117540260117842952228) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723147) (lf 3195245) (lf 5301723147) (lf 5301723147)) (node (lf 33538661834789) (lf 8265123228703135580212) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 5460866824533992112136) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980418741) (lf 111062620389426) (lf 16980418741) (lf 16980418741))) (node (node (lf 14429642899) (lf 109961632350236) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487963) (lf 990896930509520904) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321755) (lf 90169349013516) (lf 6510321755) (lf 6510321755)) (node (lf 14020102025499227553884) (lf 111063828348996) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270363) (lf 123157516910646) (lf 270363) (lf 270363)) (node (lf 127007486189767) (lf 1004421475165995044) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 81370840268820) (lf 1892581) (lf 1892581)) (lf 3293443)))) (node (node (node (node (lf 1161938600137375748) (lf 3375389) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8191210140627507527822) (lf 131955086458956) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 14966669354) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 8707836061681529323540) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3195211) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 123158993305676) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 13289119814) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 7969876236634862157862) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 9298077853035035983936) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 8707610875103090622472) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 8117450199120411656248) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 9396019212) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715726917660) (lf 107761535320076) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105595) (lf 115462009143366) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 2483200005) (lf 2483200005)) (node (lf 15100813457) (lf 113261375242286) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500821782538) (lf 105015306682418) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66528037642313) (lf 8707691955289546227748) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107700368) (lf 7084369475098456277038) (lf 16107700368) (lf 16107700368)) (node (lf 133055538446547) (lf 1004421477716131914) (lf 133055538446547) (lf 133055538446547)) (node (lf 70926084186217) (lf 1062942977796046890) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161191059) (lf 123154966773776) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 9298167931624653324364) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 107761266884616) (lf 123159866687688) (lf 123159866687688)) (node (lf 16712130745) (lf 972878681561825336) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698373275) (lf 1425454) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 122605479100436) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 8117540246923703418892) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 120960372670546) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1543577607) (lf 3277107) (lf 1543577607) (lf 1543577607)) (node (lf 56628540203047) (lf 105565330604086) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 1004423675531460664) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 8117459195324550135844) (lf 16846266603) (lf 16846266603))) (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (node (lf 133602945179827) (lf 8043645206227906461748) (lf 133602945179827) (lf 133602945179827)) (node (lf 1531274456747098132) (lf 15839256684) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 1990835) (lf 828760191998033970) (lf 1990835) (lf 1990835))) (node (node (lf 99516339626117) (lf 109961632350236) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511308769138242404404) (lf 105012487749640) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 121510733373595) (lf 8117540244724680163336) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 14496235580) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 113261375242286) (lf 121506572230805) (lf 121506572230805)) (node (lf 112163609419908) (lf 122606552842276) (lf 112163609419908) (lf 112163609419908)) (node (lf 123709890961569) (lf 97866467393556) (lf 123709890961569) (lf 123709890961569)) (lf 17249018049))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 1342130966160039946) (lf 119859653066816) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 130306960629957) (lf 891820491177246788) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788193594314358860) (lf 1062939679261524004) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9731956871) (lf 3285391) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286613) (lf 7527136373262611120182) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 76974940848136) (lf 135804116066455) (lf 135804116066455)) (node (lf 136355684057268) (lf 11946229810) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 963870385950048390) (lf 123155772080156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 67623924949035) (lf 860268902083624972) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869901) (lf 91268860657676) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025498287898684) (lf 115461874925636) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 221199) (lf 112162668904506) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 1004400584578973734) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 7969876226739257507860) (lf 1990887) (lf 1990887)) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1138823) (lf 1138823)) (node (lf 4362346525) (lf 136353804124246) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125705) (lf 882810542271004722) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 91270471270436) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033385995) (lf 3408207) (lf 5033385995) (lf 5033385995)) (node (lf 131403384971431) (lf 119860592590926) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998050958) (lf 1004418178912763974) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194347) (lf 115459861659686) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (node (lf 65424633258023) (lf 9150503904843137646664) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901705) (lf 7231925392399170682888) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 7969885253729721565240) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 7896125283639350624284) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 972882532268441612) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766861) (lf 108861046964236) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105535) (lf 129755660517446) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (node (lf 160532187619332) (lf 100067638165556) (lf 160532187619332) (lf 160532187619332)) (node (lf 129206509478091) (lf 882810542673657912) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196222757368004680) (lf 972867685371576356) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 15944059559941) (lf 3473751) (lf 15944059559941) (lf 15944059559941)) (node (lf 63225878454323) (lf 7084369478396991160372) (lf 63225878454323) (lf 63225878454323)) (node (lf 1089990970954113170) (lf 14093639762) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1657395039200723048) (lf 108863060230186) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161240211) (lf 109960827043856) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9150593984532266614870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354476007624) (lf 108860778528776) (lf 136354476007624) (lf 136354476007624)) (node (lf 16711884985) (lf 13153894460) (lf 16711884985) (lf 16711884985))) (node (node (lf 33537051025421) (lf 1572928) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601592) (lf 1004411578487455764) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778319) (lf 6789140490831622602772) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 14496366680) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 4764852231) (lf 4764852231)) (node (lf 1324114369164140550) (lf 136351656640566) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 51132458688525) (lf 108864469516348) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943787) (lf 8707773020082839044132) (lf 16040943787) (lf 16040943787))) (node (node (lf 918813498284261508) (lf 3342691) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1089973376620331187) (lf 7600959377255090946100) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 47834326425623) (lf 1004421478253002834) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315699) (lf 828760194950823986) (lf 16846315699) (lf 16846315699))) (node (node (lf 98966046916740) (lf 123155772080156) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184565) (lf 1004411577682149384) (lf 136902151184565) (lf 136902151184565)) (node (lf 138003407855771) (lf 6789068428839538032652) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 972892974139195452) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 109963242962996) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 1004411579561197604) (lf 1630279) (lf 1630279)) (node (lf 1153045214564941984) (lf 7231952420594004721684) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9482761497348356702400))) (node (node (node (lf 110510650499207) (lf 3178821) (lf 110510650499207) (lf 110510650499207)) (node (lf 129204361715851) (lf 138551351017536) (lf 129204361715851) (lf 129204361715851)) (node (lf 1062970472097464516) (lf 13153894463) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091621) (lf 97867675353126) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706443) (lf 3482023) (lf 13892706443) (lf 13892706443)) (node (lf 11363464594523139899412) (lf 7527136375461634375738) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061472918) (lf 666607515668217864) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147507) (lf 882806686598266936) (lf 8121147507) (lf 8121147507))) (node (node (lf 2214764553) (lf 7084333436405832597532) (lf 2214764553) (lf 2214764553)) (node (lf 138001260109995) (lf 860280996711710732) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398229021) (lf 7231952416195958210572) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050861) (lf 129755526299716) (lf 17249050861) (lf 17249050861))) (node (node (lf 1319063) (lf 113262583201856) (lf 1319063) (lf 1319063)) (node (lf 1035941177416278150) (lf 1004413778718703654) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315726437) (lf 108861583835156) (lf 7315726437) (lf 7315726437)) (lf 3244301)))) (node (node (node (node (lf 1089541) (lf 3473695) (lf 1089541) (lf 1089541)) (node (lf 794657) (lf 136354475212896) (lf 794657) (lf 794657)) (node (lf 972888033719779464) (lf 11945893938) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781959) (lf 97867541135396) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3539279) (lf 10403029131) (lf 10403029131)) (node (lf 16174817455) (lf 138552827412566) (lf 16174817455) (lf 16174817455)) (node (lf 6107619411) (lf 990900776048754758) (lf 6107619411) (lf 6107619411)) (node (lf 16040943823) (lf 129753513033766) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 9298140907827865796680) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 101164197019656) (lf 6510288969) (lf 6510288969)) (node (lf 70926621024313) (lf 115461069619256) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10537361555) (lf 7896134290838605381660) (lf 10537361555) (lf 10537361555)) (node (lf 11658900736126696718364) (lf 105012756545548) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 123709890863261) (lf 7969903243938975268876) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056383) (lf 120959835799626) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 11074117765) (lf 11074117765)) (node (lf 1315106070263537668) (lf 112162266251316) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 129206509461643) (lf 909832140437930040) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449976939) (lf 7453367401470543560740) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474236461066) (lf 3277149) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 63225878437907) (lf 9150404814656219037748) (lf 63225878437907) (lf 63225878437907)) (node (lf 6241804357) (lf 14967046232) (lf 6241804357) (lf 6241804357)) (node (lf 140753663541484) (lf 115460130095146) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 172051) (lf 138548129792016) (lf 172051) (lf 172051)) (node (lf 3825655861) (lf 1004379691844468744) (lf 3825655861) (lf 3825655861)) (node (lf 50033349713947) (lf 7969903241739952013320) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 107759119401020) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237020685) (lf 1753174) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526433) (lf 1004423673115541524) (lf 12953526433) (lf 12953526433)) (node (lf 1827023) (lf 7748371182666264117268) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 15838576744) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 11208302727) (lf 11208302727)) (node (lf 100067236438150) (lf 113262180548666) (lf 100067236438150) (lf 100067236438150)) (node (lf 59928551661581) (lf 1826876) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 11006705700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 7896125296833490157620) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 1004423677678944344) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980533429) (lf 107764085456946) (lf 16980533429) (lf 16980533429))) (node (node (lf 450583) (lf 98966515908636) (lf 450583) (lf 450583)) (node (lf 136352328261814) (lf 14966390792) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 666609717644263436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 129749620686908) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084564) (lf 105565330604086) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106405347334) (lf 14966620196) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 876647) (lf 882786895388966932) (lf 876647) (lf 876647)) (lf 3219847))) (node (node (node (lf 900799099506311300) (lf 3342661) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128655344099466) (lf 119860189937736) (lf 128655344099466) (lf 128655344099466)) (node (lf 8707854107422429315212) (lf 945863686705791044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 7969822193439333613606) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 99517816152213) (lf 9298077849736501100602) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401673) (lf 8117233999950018412552) (lf 5973401673) (lf 5973401673)) (node (lf 7986896951) (lf 990893079265771576) (lf 7986896951) (lf 7986896951))) (node (node (lf 5973155861) (lf 7896017197248293535772) (lf 5973155861) (lf 5973155861)) (node (lf 1126004372998078634) (lf 1004403881369075724) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321693) (lf 8707691942095406694412) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606910172) (lf 8707809066472044118084) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269911) (lf 112163608428616) (lf 1269911) (lf 1269911)) (node (lf 48933166964805) (lf 1004418176765280294) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 9932963860) (lf 7315693605) (lf 7315693605)) (lf 3440913))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 155653) (lf 155653)) (node (lf 1564823) (lf 113263388508236) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 882810541734133802) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876165) (lf 8707809040083765051412) (lf 1876165) (lf 1876165))) (node (node (lf 1006739467) (lf 3293511) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 113263388508236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879339945998) (lf 1062957277017636932) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135039063399366860) (lf 972868784883204134) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1224996691971784716) (lf 3187075) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12416622741) (lf 8265060184905422045248) (lf 12416622741) (lf 12416622741)) (node (lf 6510288983) (lf 7969732104954111623176) (lf 6510288983) (lf 6510288983)) (node (lf 16712130743) (lf 107764488110136) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832359645192) (lf 8264979100320919928860) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 68723839311931) (lf 909832137485139980) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241755165) (lf 972854491232043020) (lf 6241755165) (lf 6241755165)) (node (lf 1007727) (lf 8707854102468317904964) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1409392645) (lf 1409392645)) (node (lf 12953329821) (lf 100067235512366) (lf 12953329821) (lf 12953329821)) (node (lf 58829174317131) (lf 1004418177570586674) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129454243913) (lf 7969822192339821985828) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 3342675) (lf 11476885643) (lf 11476885643)) (node (lf 16107552912) (lf 138553498501216) (lf 16107552912) (lf 16107552912)) (node (lf 12470512453668972421138) (lf 13556768842) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 8855513644349823500462) (lf 7969822195638356869162) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 1179664) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8265123241897275113548) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043081) (lf 972852292208787464) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643749955258445145505848) (lf 7969939296925250109496) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 8265123215508996046876) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 1004392886789505044) (lf 516143) (lf 516143)) (node (lf 1135030266232520860) (lf 120955675049996) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958079) (lf 8707836091368343273546) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7231862348606289805445) (lf 3522863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125356406513796) (lf 131953475846196) (lf 125356406513796) (lf 125356406513796)) (node (lf 1053962173263995018) (lf 945860937456959544) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7181262891) (lf 882795693897973796) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479093899) (lf 3440993) (lf 112710479093899) (lf 112710479093899)) (node (lf 11289920815357227327506) (lf 7379562419573154644020) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 5973254165) (lf 852063) (lf 5973254165) (lf 5973254165)) (node (lf 2023667) (lf 8117513241818613563434) (lf 2023667) (lf 2023667))) (node (node (lf 434197) (lf 100066027552796) (lf 434197) (lf 434197)) (node (lf 66524816023605) (lf 860280996443275272) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 129751499767816) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 972888576092618812) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 2064508) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512800755716) (lf 860288694903832612) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 12987084341976450695200) (lf 7748380189865518874644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050817) (lf 1062968266563846232) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 109964048269376) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 120959097602108) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429734148749317144652) (lf 972867686445547556) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3154239495) (lf 3244397) (lf 3154239495) (lf 3154239495)) (node (lf 33538661834773) (lf 9298167918430513791028) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415255) (lf 6051162634893771505672) (lf 135804250415255) (lf 135804250415255)) (node (lf 138555110080740) (lf 115460666966066) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 12282159239) (lf 112160655638556) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232307) (lf 1004423672310235144) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555817037) (lf 738667311682322444) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025499227553852) (lf 7969903274725300846660) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270359) (lf 136351656640566) (lf 270359) (lf 270359)) (node (lf 113812943986823) (lf 990896932388569124) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925349) (lf 1062930883168141332) (lf 1925349) (lf 1925349)) (lf 3178761)))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 136353133035596) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 105014769811498) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 990873288862040084) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3244363) (lf 2885804043) (lf 2885804043)) (node (lf 16040452267) (lf 131955086458956) (lf 16040452267) (lf 16040452267)) (node (lf 131405532684431) (lf 13288333382) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 108862791794726) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956873) (lf 3506557) (lf 9731956873) (lf 9731956873)) (node (lf 31339772796967) (lf 9298167925027583557696) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 7231889363602151653384) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 882806689014251576) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378259) (lf 7600959364060951412764) (lf 1946378259) (lf 1946378259)) (node (lf 35738221977629) (lf 14966423564) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890977997) (lf 7969876222341210996748) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105591) (lf 118760544075846) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 4630683653) (lf 4630683653)) (node (lf 15101075617) (lf 123156980039726) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094859710474) (lf 1062954527366152242) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 108807751488355205487820872) (lf 882795691481989156) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 9150422825756193669166) (lf 1466419) (lf 1466419)) (node (lf 119861130453138) (lf 111063493050442) (lf 119861130453138) (lf 119861130453138)) (node (lf 13577380161132323242088) (lf 107763548586026) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9298276018015710412876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007638) (lf 7969876220142187741192) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775325369) (lf 8707836081472738623544) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043618171440365453450) (lf 1474612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 882810540257738772) (lf 1564847) (lf 1564847)) (node (lf 794719) (lf 972854492306014220) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 14093713490) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 2617319431) (lf 2617319431)) (node (lf 1324087980348203014) (lf 109963377180726) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 59928551710789) (lf 105015709335608) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 891802893152731172) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093893) (lf 3539297) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816485367955) (lf 8265006135112823734324) (lf 102816485367955) (lf 102816485367955)) (node (lf 1531274456746983444) (lf 15838576735) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 16577880275) (lf 7231952437086679138354) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 112160655638556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 122604673794056) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003542139035) (lf 972852293282758664) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 14764703804) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 100067638165556) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026932878649892996) (lf 882810541331480612) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1153045214564942040) (lf 7969795161945964691476) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 17248952545))) (node (node (node (lf 1140924423) (lf 3506497) (lf 1140924423) (lf 1140924423)) (node (lf 1342130966965346314) (lf 123158187999296) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 121509793800333) (lf 1004411581708681284) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 7231889380094826070054) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745239183) (lf 3375473) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 9150449851752004452406) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 7969624018563054534664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138554707312820) (lf 129754318340146) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 1543675913) (lf 131951865233436) (lf 1543675913) (lf 1543675913)) (node (lf 94905178124558541550665754) (lf 1004384090159480844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 93467883945996) (lf 8389369947) (lf 8389369947)) (node (lf 16980599021) (lf 118760409858116) (lf 16980599021) (lf 16980599021))) (node (node (lf 188431) (lf 119859250413626) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 1004403883113906214) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 8117450179329202356244) (lf 1990891) (lf 1990891)) (lf 3522827)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 6509830173) (lf 138552827412566) (lf 6509830173) (lf 6509830173)) (node (lf 119310502109321) (lf 1004410480989077554) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 7453250307880231714852) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033517067) (lf 3440975) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 138552290541646) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998018190) (lf 972886383981690950) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194343) (lf 118758396592166) (lf 16175194343) (lf 16175194343))) (node (node (lf 720655664502898824) (lf 3408255) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 8265105225299742343240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729161) (lf 97865662087176) (lf 729161) (lf 729161)) (node (lf 66528440295513) (lf 8707755016679445807160) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959644171) (lf 8043699236229295472668) (lf 3959644171) (lf 3959644171)) (node (lf 11658630518499585720348) (lf 1004421473555382284) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 121510733389981) (lf 8117459182130410602508) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056439) (lf 972886378143219782) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 160535408967717) (lf 102266661453876) (lf 160535408967717) (lf 160535408967717)) (node (lf 113813212455051) (lf 1004410481391730744) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196226605860044872) (lf 990882084149493796) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42333143965709) (lf 3359067) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439284424723) (lf 7379517383576880857140) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241853523) (lf 14966997074) (lf 6241853523) (lf 6241853523)) (node (lf 1657395039200706664) (lf 8117459198623085019178) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161436819) (lf 112159850332176) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 9298167939321234718810) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 7969885227341442498568) (lf 1794139) (lf 1794139)) (node (lf 141303956054201) (lf 945863679390810172) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143888187405) (lf 1638472) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268288241696) (lf 12819005460) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843423) (lf 738671706776043540) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 129756868477016) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 105565599039546) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 122608834625596) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 115459727441956) (lf 16846250187) (lf 16846250187))) (node (node (lf 918820095555379338) (lf 3178857) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1089971177462849682) (lf 7896107282434980642868) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 103366625961301253300994070) (lf 1004423677276291154) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 11945869362) (lf 16309182643) (lf 16309182643))) (node (node (lf 810733704834072708) (lf 131951865233436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 909832137216704520) (lf 105565532897460) (lf 105565532897460)) (node (lf 138003407790235) (lf 7231790286609372577804) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 1062964968028782652) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 112162266251316) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 11006369828) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564909216) (lf 101165002326036) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162371))) (node (node (node (lf 110510650499205) (lf 3195205) (lf 110510650499205) (lf 110510650499205)) (node (lf 102266259726474) (lf 112163608428616) (lf 102266259726474) (lf 102266259726474)) (node (lf 990904631520952460) (lf 13154902084) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823949) (lf 828753594928267302) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222791) (lf 3506545) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 7896071256936496496698) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 7231790284410349322248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 12348522552) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475605) (lf 6715425576528734748700) (lf 3825475605) (lf 3825475605)) (node (lf 138001260109979) (lf 860285394758287372) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 7453313345080875483148) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 7969939303522319876164) (lf 17249050845) (lf 17249050845))) (node (node (lf 1319055) (lf 123158187999296) (lf 1319055) (lf 1319055)) (node (lf 1035945575462789254) (lf 12819152934) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047258181) (lf 111060607123476) (lf 7047258181) (lf 7047258181)) (lf 3293453)))) (node (node (node (node (lf 872488965) (lf 3490079) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 138553498501216) (lf 4362346513) (lf 4362346513)) (node (lf 118760746303624) (lf 12819251250) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781927) (lf 7969795170742057713700) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3162451) (lf 11476770955) (lf 11476770955)) (node (lf 16174669969) (lf 123159932829786) (lf 16174669969) (lf 16174669969)) (node (lf 7718232147) (lf 1004423676470984774) (lf 7718232147) (lf 7718232147)) (node (lf 16040943791) (lf 972868785957175334) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 9150593976835685220424) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967257) (lf 7969822176946659196936) (lf 8120967257) (lf 8120967257)) (node (lf 66527500640313) (lf 118759604551736) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361547) (lf 8043708243428550230044) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 122604942589964) (lf 1564735) (lf 1564735)) (node (lf 139103322218653) (lf 8117477196528920117260) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 13556842570) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 13221601413) (lf 13221601413)) (node (lf 12080947332) (lf 113261777895476) (lf 12080947332) (lf 12080947332)) (node (lf 129207314768011) (lf 12348547128) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255283307) (lf 107763145932836) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887797112474035109892) (lf 3342685) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11289668611578937106450) (lf 7084387492795500675124) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 6241804309) (lf 14765514844) (lf 6241804309) (lf 6241804309)) (node (lf 1990771) (lf 118758665027626) (lf 1990771) (lf 1990771))) (node (node (lf 29139004465171) (lf 8265006115321614434320) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543159) (lf 1004384089891045384) (lf 4362543159) (lf 4362543159)) (node (lf 104575551798932480008470554) (lf 115457848393736) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615723) (lf 1062957271447273532) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569877) (lf 1785946) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248559289) (lf 105013293416468) (lf 17248559289) (lf 17248559289)) (node (lf 1843297) (lf 7969732111551181389844) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 8117540285406610391122) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 13355786375) (lf 13355786375)) (node (lf 126456052433063) (lf 119859250413626) (lf 126456052433063) (lf 126456052433063)) (node (lf 59929625468941) (lf 115461539381308) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613))) (node (node (lf 1140973579) (lf 3342697) (lf 1140973579) (lf 1140973579)) (node (lf 33538930286643) (lf 8043699249423435006004) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415315) (lf 118760074444888) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980582629) (lf 7969876243231931924530) (lf 16980582629) (lf 16980582629))) (node (node (lf 712727) (lf 100066027552796) (lf 712727) (lf 712727)) (node (lf 136352328261812) (lf 945860934235734024) (lf 136352328261812) (lf 136352328261812)) (node (lf 9224371956933029609626) (lf 7231862344203410636812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019261) (lf 108864805060676) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 990879889489084556) (lf 109963377180726) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504451858438) (lf 945860936114782244) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 942183) (lf 9932603412) (lf 942183) (lf 942183)) (lf 3227907))) (node (node (node (lf 109960357789828) (lf 3162439) (lf 109960357789828) (lf 109960357789828)) (node (lf 1053944579064422538) (lf 123158724870216) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1062970472097415308) (lf 1004418178778546244) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135039063399416036) (lf 8707691956389057855526) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 12148170917) (lf 8265105217603160948794) (lf 12148170917) (lf 12148170917)) (node (lf 8120901719) (lf 8707529810309797806088) (lf 8120901719) (lf 8120901719)) (node (lf 7986667575) (lf 101162049568824) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475593) (lf 8043591149838238384156) (lf 3825475593) (lf 3825475593)) (node (lf 1126004372998078618) (lf 122604942229516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057741) (lf 882782497342455820) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056891) (lf 8117540277710028996676) (lf 1056891) (lf 1056891))) (node (node (lf 1269903) (lf 123158724870216) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 1004421475300212774) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 129752305074196) (lf 6778560549) (lf 6778560549)) (lf 3457297))))) (node (node (node (node (node (lf 90119) (lf 3490073) (lf 90119) (lf 90119)) (node (lf 1826967) (lf 119860458373196) (lf 1826967) (lf 1826967)) (node (lf 57730333745221) (lf 891817740988891178) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876133) (lf 8117540251321749930004) (lf 1876133) (lf 1876133))) (node (node (lf 1812045835) (lf 3342663) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 117661435084876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879339913230) (lf 1062972120760156228) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 1062940778772791334) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971784712) (lf 3219847) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12148056213) (lf 8855355995265201438784) (lf 12148056213) (lf 12148056213)) (node (lf 66526426882121) (lf 8707601867903835865096) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 7748515317645549535288) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330573028833030750216) (lf 7527136358968959959068) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 33539064504349) (lf 9395757068) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369885) (lf 1062926485121630220) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 1062957271447568452) (lf 974959) (lf 974959)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 2483134469) (lf 2483134469)) (node (lf 15100813469) (lf 105564793733166) (lf 15100813469) (lf 15100813469)) (node (lf 58829174300683) (lf 1004421476105519154) (lf 58829174300683) (lf 58829174300683)) (node (lf 66527500755017) (lf 8117396144929766834212) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624369291) (lf 3375445) (lf 13624369291) (lf 13624369291)) (node (lf 131954281660560) (lf 136355548954736) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361377491) (lf 14966931530) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 891806189405831210) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 98965710602256) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 9298140910026889052236) (lf 135801968418983) (lf 135801968418983)) (node (lf 136904298930377) (lf 990866690986704904) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872528070709319761976) (lf 8117513249515194957880) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 12550627467) (lf 9298140883638609985564) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 1004393986301149204) (lf 1581247) (lf 1581247)) (node (lf 1135028616763637916) (lf 9396092940) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445859000902036996286) (lf 8707854105766852788298) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1105927) (lf 3162419) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 136351522422836) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212746) (lf 1004418177973239864) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 109412288176133265261412394) (lf 8707745998485074772004) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 86321394720901) (lf 3473761) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619602099) (lf 7527136372163099492404) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241689621) (lf 1826920) (lf 6241689621) (lf 6241689621)) (node (lf 2056435) (lf 8117540263416377835562) (lf 2056435) (lf 2056435))) (node (node (lf 3557007381) (lf 102265050841116) (lf 3557007381) (lf 3557007381)) (node (lf 8120639541) (lf 860285394489851912) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439131) (lf 7969939270536971042824) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 1062960569982206012) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736230924) (lf 105564793733166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 112713432342661) (lf 1004403882979688484) (lf 112713432342661) (lf 112713432342661)) (node (lf 12987084341976450662432) (lf 93468420816916) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 17249018097))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 58827831861259) (lf 112163071557696) (lf 58827831861259) (lf 58827831861259)) (node (lf 121509793849485) (lf 122610311200828) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314408012) (lf 8707836070477622345764) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5301985295) (lf 3309933) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 7084387493895012302902) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 6789032397843495747592) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461781422260) (lf 118759201898546) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 14429642887) (lf 117658213859356) (lf 14429642887) (lf 14429642887)) (node (lf 33539064422427) (lf 105012488110088) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057755) (lf 8707601870102859120652) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227422780) (lf 8117477227315245695044) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270351) (lf 138550679928886) (lf 270351) (lf 270351)) (node (lf 127008023060679) (lf 1004423674189283364) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 107762072190996) (lf 1990885) (lf 1990885)) (lf 3211529)))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 1138821) (lf 1138821)) (node (lf 270365) (lf 138552156323916) (lf 270365) (lf 270365)) (node (lf 119310502125765) (lf 1004403883919212594) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 1062930883168501780) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033287691) (lf 3342667) (lf 5033287691) (lf 5033287691)) (node (lf 11745419407) (lf 136353133035596) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998051014) (lf 14966898758) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449960527) (lf 7969885243834116915238) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731940489) (lf 3539325) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508531) (lf 9298239982621621616704) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120967257) (lf 93467615510536) (lf 8120967257) (lf 8120967257)) (node (lf 16577650871) (lf 8707746009480191049784) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378251) (lf 8043681221830785957916) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311925) (lf 945860934504169484) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218715) (lf 8117450174931155845132) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 120959567364166) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (node (lf 1008911880453062800) (lf 136351119769646) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175328519691929477130) (lf 105015708975160) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 13282196226605860044900) (lf 891802890870947876) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 15944059559947) (lf 3408215) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439284441139) (lf 9298023799943902789678) (lf 32439284441139) (lf 32439284441139)) (node (lf 133055269986450) (lf 14093533247) (lf 133055269986450) (lf 133055269986450)) (node (lf 1657386792662171752) (lf 7969876238833885413418) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 100065222246416) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 8265123242996786741326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221000) (lf 882780300735184904) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249018073) (lf 1062950674377801784) (lf 17249018073) (lf 17249018073))) (node (node (lf 1286173) (lf 1490998) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1004410478975811604) (lf 1581121) (lf 1581121)) (node (lf 778331) (lf 8707836057283482812428) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 129756465823826) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 4764803079) (lf 4764803079)) (node (lf 1324114369164197927) (lf 112162400469046) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 42336231399437) (lf 107764957872188) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 111061680865316) (lf 15906726059) (lf 15906726059))) (node (node (lf 702640716170477700) (lf 3162467) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213615283) (lf 9150449850652492824628) (lf 133603213615283) (lf 133603213615283)) (node (lf 1761367) (lf 15839518828) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 101167015591986) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771907383428) (lf 113260167282716) (lf 85771907383428) (lf 85771907383428)) (node (lf 136901614297269) (lf 882810539452432392) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407855819) (lf 8707836055084459556872) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 852028) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 102266661453876) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357748953220) (lf 1004410480049553444) (lf 125357748953220) (lf 125357748953220)) (node (lf 1013431976714764448) (lf 801722104512135188) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 17248952513))) (node (node (node (lf 4899086345) (lf 3522881) (lf 4899086345) (lf 4899086345)) (node (lf 102816082649227) (lf 131954281152576) (lf 102816082649227) (lf 102816082649227)) (node (lf 130305886822541) (lf 909834889686761540) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 93469628776486) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892722831) (lf 3441009) (lf 13892722831) (lf 13892722831)) (node (lf 33538661720085) (lf 9298023804341949300790) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 8117197971152999383048) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138555109966004) (lf 8117513246216660074546) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 3825393685) (lf 136349911810076) (lf 3825393685) (lf 3825393685)) (node (lf 94905178124558541550600218) (lf 1004392886252634124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869853) (lf 97865930522636) (lf 6241869853) (lf 6241869853)) (node (lf 16980599005) (lf 120959433146436) (lf 16980599005) (lf 16980599005))) (node (node (lf 86441664369572614215221262) (lf 109964048269376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865450695) (lf 1004410480183771174) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 133056612319460) (lf 882786897804951572) (lf 133056612319460) (lf 133056612319460)) (lf 3178765)))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 1204363) (lf 1204363)) (node (lf 270353) (lf 123159932829786) (lf 270353) (lf 270353)) (node (lf 118760746303684) (lf 891817741525762098) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911047) (lf 93469494558756) (lf 16040911047) (lf 16040911047))) (node (node (lf 80396297311661228071944203) (lf 3457359) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 123159664394326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1004421477447696454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 120957419880486) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 9150548940839411433544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 991321) (lf 828737102253850632) (lf 991321) (lf 991321)) (node (lf 66528440295481) (lf 111063023042616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107389979) (lf 8265060165114212745244) (lf 6107389979) (lf 6107389979)) (node (lf 11658900736126696767540) (lf 990896930777956364) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 139103053766813) (lf 891789699013197836) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 115462277578826) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 160535408844804) (lf 105565196386356) (lf 160535408844804) (lf 160535408844804)) (node (lf 120410282221707) (lf 891817741928415288) (lf 120410282221707) (lf 120410282221707)) (node (lf 13282196226605860028488) (lf 90166933291044) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 63225878470707) (lf 7527091336166825705524) (lf 63225878470707) (lf 63225878470707)) (node (lf 5973368901) (lf 14497079384) (lf 5973368901) (lf 5973368901)) (node (lf 16175194349) (lf 891806191687614506) (lf 16175194349) (lf 16175194349))) (node (node (lf 7748434236364146507923) (lf 123154966773776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 105012756471820) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 891787499989942280) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315055288) (lf 972885277557686332) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537319477269) (lf 1671244) (lf 33537319477269) (lf 33537319477269)) (node (lf 11806492703664705601568) (lf 9932890132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827035) (lf 7231862348601457147924) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 14764802140) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 109963645616186) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468997) (lf 1564732) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 118758262374436) (lf 16846250155) (lf 16846250155))) (node (node (lf 918820095354028164) (lf 3211625) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1089973376486105234) (lf 8043681235024925491252) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 103367511432038939215151126) (lf 115461539561554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980582643) (lf 972875381952970802) (lf 16980582643) (lf 16980582643))) (node (node (lf 98966516703364) (lf 136349911810076) (lf 98966516703364) (lf 98966516703364)) (node (lf 1116998273120780468) (lf 12818907144) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956933029675210) (lf 81373255860236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 990910671452045372) (lf 16846119099) (lf 16846119099))) (node (node (lf 720662262378037388) (lf 119858847760436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504854519879) (lf 12819136548) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 843877) (lf 7748461254658811691028) (lf 843877) (lf 843877)) (lf 3187075))) (node (node (node (lf 79174032212100) (lf 3227973) (lf 79174032212100) (lf 79174032212100)) (node (lf 128655344124075) (lf 113263120072776) (lf 128655344124075) (lf 128655344124075)) (node (lf 1062962225558880396) (lf 13154115652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091597) (lf 7231952430489609371686) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706439) (lf 3539313) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740181) (lf 8265006138411358617658) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 81372987424776) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 945857082320977976) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825377289) (lf 7084360458003596869660) (lf 3825377289) (lf 3825377289)) (node (lf 138001260044443) (lf 1004400582834143244) (lf 138001260044443) (lf 138001260044443)) (node (lf 6510321741) (lf 101164465455116) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653533) (lf 8117513256112264724548) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564833) (lf 136352327729216) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442438) (lf 11140849702) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7047258149) (lf 118757188632596) (lf 7047258149) (lf 7047258149)) (lf 3326221)))) (node (node (node (node (lf 1409359877) (lf 3522847) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 138554572243056) (lf 6509830161) (lf 6509830161)) (node (lf 118760746287240) (lf 11946156082) (lf 118760746287240) (lf 118760746287240)) (node (lf 15503777959) (lf 828752495416639524) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3195219) (lf 13624254603) (lf 13624254603)) (node (lf 16174817425) (lf 138553095848026) (lf 16174817425) (lf 16174817425)) (node (lf 7718264915) (lf 108864469794886) (lf 7718264915) (lf 7718264915)) (node (lf 16040911055) (lf 828755793951522858) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422773267) (lf 85771570872336) (lf 3422773267) (lf 3422773267)) (node (lf 101717107859607) (lf 9298167929425630068808) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 828737105206640648) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070710259417176) (lf 120958627840056) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12550643867) (lf 8265069172313467502620) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 1062954524816015372) (lf 532543) (lf 532543)) (node (lf 139103053652125) (lf 8707773006888699510796) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023647) (lf 129755928952906) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074183301) (lf 3440943) (lf 11074183301) (lf 11074183301)) (node (lf 15302295717) (lf 117659824472116) (lf 15302295717) (lf 15302295717)) (node (lf 1053962173398221003) (lf 12819300408) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7315742795) (lf 7748515306650433257508) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797112474236461060) (lf 3318163) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11289920815357227335731) (lf 7379535397975390371892) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5570600981) (lf 14764728412) (lf 5570600981) (lf 5570600981)) (node (lf 7986896947) (lf 120957688315946) (lf 7986896947) (lf 7986896947))) (node (node (lf 3557007381) (lf 1277980) (lf 3557007381) (lf 3557007381)) (node (lf 66524816023607) (lf 860277697908342792) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 118756383326216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 13288128572) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 1835104) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231119008) (lf 1004393987374891044) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12987084341976450695256) (lf 8117306064141126238228) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249050873) (lf 8707836095766389784658) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3178813) (lf 11208351879) (lf 11208351879)) (node (lf 126455515504774) (lf 123157785346106) (lf 126455515504774) (lf 126455515504774)) (node (lf 121509793849541) (lf 122609640030268) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930667) (lf 7969939285930133831716) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154255887) (lf 3539307) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 8265060178308352278580) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 1062972122102333528) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980582581) (lf 8117450195821876772914) (lf 16980582581) (lf 16980582581))) (node (node (lf 5838921751) (lf 102265050841116) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 945830694914506760) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 7305649320498383061004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889492541) (lf 7969885260326791331908) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 990878240020267148) (lf 112162400469046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504854511622) (lf 1004418176631062564) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 942187) (lf 945837291111677972) (lf 942187) (lf 942187)) (lf 3260675))) (node (node (node (lf 109960827576454) (lf 3211591) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1004421477313478724) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 882796790993616934) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170901) (lf 9298167921729048674362) (lf 12148170901) (lf 12148170901)) (node (lf 729175) (lf 6789140484234552836104) (lf 729175) (lf 729175)) (node (lf 16712130803) (lf 1062950674377441336) (lf 16712130803) (lf 16712130803))) (node (node (lf 5973155849) (lf 8264952078723155656732) (lf 5973155849) (lf 5973155849)) (node (lf 1126004372998013082) (lf 882810539720867852) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555702301) (lf 891789696731414540) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056887) (lf 972885278631592004) (lf 1056887) (lf 1056887))) (node (node (lf 1564827) (lf 131954818023496) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 1004423674323501094) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 7969939277134040809492) (lf 1941733) (lf 1941733)) (lf 3490065))))))
set_option maxRecDepth 524288 in
private def p40119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed4861871f1a4f231447ec8ff11f933ce2d682150af6170a677c3490682276a674cce919de06f40df8ce299df33ec0dc8cee99d333cc67481bb1a4d444e02d9111806601da868c60921a1443e36a8135095d443687785eea21716b43de85c320c20eda29ec193093614f2884c6590bdd441e01c8080a04b00f4812437d87520df2882c03500b601da881c45f07a127de4fb833d13c9440602183d0a1ff04ac25850fda1de43ca87dc033029e43e600a8076a1ef16e42da852ca1eb0b6400c826f034e0dfa879c05b04c143c62db85b9095543be30e86190f4d43b609584ae9a931d341be4d479a8e352425c8d4a9a8f130c25e8d469cc339846dd84bb1b7d398626384bf1cc1415e3e09056a1d71f141df50e98c060902873c8db0fd322fc3f450e5806601f2801c33302ca01f241dd0031075438e06f8286a1c3088c2cf90dc86ff0ea41bf50df87521d341bf50dd833e077286dc659015209ea7afc7ab0ecd2b3e5678d9c9b6317d43194d9f8d421a742f74d9d811209b22eac7cd0ba936466c88f7f080a3d7a6c8c40b07fe3e526c4c51f16292c7628585050a122c726a9cd8902fe05e46a94d899af205dc6ac4aed95da36246c7844d1b6136265768d89089636426c4c45115db367c6ce84571b112b3e7fd87ee95772bb45678ab306922aea567c33d06822b3a86cc7950f161cda7c2c453089e3e1286bc3a90d8e1b2c1bd50d5812a09b243cc8bf10f1090e30480430485434e01d823ca1a3010c12050cf844e1e643c5859b0ba543362f485eb0eb1432e2f285e70eb13f7630f8fdca193051c0e150c78f361e5c3ca8257066a080c14b50c58f361e5c12c8296a187143c2e144938b6a03bc24950c1874e1f4411683bea17f1f442e950bd8f8a1dea85dc68d074a037c14250b98f620ed285bc5ad0f72171285ac307215142ce2fd8641011240f41358ffb104142c684087bf0f4d42be2dd85b907ed429e3e890a6a15b0a5c05180f9088542ae04a826a908f24144234301860242a601f8242a14f16d411685d4a14b03bc08a50a3826a12ca18ac3a3062942863f38874a0bb0e7c82e509f80460f1284ec06101f20fda84dc06721330a4412f509786323f7284acf6d08ae3ec2849cf6d08b6368a848c09f0881423e0d0819d088142362dc86850032066c105508b922620ea844c1f704120452843c5ad0b8a0704842c8c3101b242c4065083a0062242840c74920ff1d1c2f740d98ca21a9206ac0d5001e036283ec09f088541ce83d8f7320e63d8a83dd07b089e11346d4507b9f3e116c6cc50799a5635142268d38a0ef1d2c2cb877aa0eb064c2a0507388aa11346c550718d1a1aca803c5bb01f2401a837c09f088941b66958d4508b633aa835d06b1ee611646d4506b88ae11746c550699d36116c6b550679b4a3ee422d8f6ea0cb193433f50638b5a088482e85c520c321b4464c8cb1191417e01d8240a0bb08841dc505b80723ffc00c50598e8a065c1b650578d261e9a82ac5b707521d5c3d350538daa04d416a41e18d8a17bc38086ea83bf077c0f881e0a07f178481f8668a0a317dc11c504f8c2a01541ee504d846e241e03888230fcf241c3f3504b821e01da824c1af0a6a1d6c2d350478e9a1e9a822c8e51049410e4568913100541063eb8872a07f238448288cea07b009c11d503b8c7e199281cc031021e034a81bc6410cc940d606781c9039e082a819c3c50cd240c643b88e591f22392817c5e504f140b60d7814ea0571c3c0b48330911322244828872a053004c007807aa04f22244828820a04b11b41e850238e1e05a42785021842a07bc2e188151226230280fc03d079940760dd845d017d406e0c390198e4a405e40388cb1201055e3a5855a82a3055c008815081030274067407f8102003403f466b8b6a1752333c66b0bb2199a80acfff0299120e7cf84831f25404e31f84510cd1404632c80a90885403e3aa837aa01b176c318500b813a0a2413c5009829a005c7ff8111019d3ffe0938125041520b67ff882ca00f1a8c24944978b761a8c24b4fd585fe3f52802c5bb09253fb64188885917e2212419cfed1065400e48988ec90fb241444447d78fae21f2800c87d1fff241446a4ffd88de397270ac6410c7e38527fdc90510653fe600b81549fef21fc4454ff580063fce320826a91af18441ed484b88d60f423edc7db11ad1f863f0884a90ff1f6c43f4ff1860208f27f7c66911123fb648288e09fd718141e8483582520552417c82f120e20d27f4c7b30e413f9e482882c9093212441bc8f9106d3f9609581549fc7231c3fec8f30ff91a160b1816700311a0634285e50d013f860b2816100313f7e3a581a10ab53f760338260876f0e7c1db4fdb85ee1bbe09482d48dd31bbc2f386e895db0d1c1a1833b15d929767ed838114ba158c52f4fdb94d6158c5364fd99fb212d42608f069fb33c2425d8f249faf115c6a04fd582523f4e36582d49e3307cc0fd81dc9e1f06740d084449e073c3c78c845b1e053c3e22a844f1e1d3cc622d8f309fa307d40fe81dc9a6b0ff420584071a693f367e68fd105ba0ba470d4fd19daa0b7c7184fcf8f261e2c0cf837c9f9b3b3c71182e31de93f2601e8fc89f9700e40aa4e01896e13047004ce599ca3f2c00e80211aa13f2e6728cf1004e338a672c01f004a00ac6724fc988c60f427e3c2210769) (q (ReplayFast.packedGroup 6 0x1baa902c78d0f2a1dea901c66924031fdc47451ff8e0e1e9a8fec42323f71a4424251f98ea20df48fbc6cf0f4d47d63488284a3e7089486e51f18c6647be3ed8822a3db21b446485c6a3d700a405e51e98faa208411d51a78722469a88fd11f0209479e3ce8296a3cb16048f1c7af0b8947863a0836ea3bf1f342e951dd8c9e09da8edc605079d47660378106a2ef08848bb5167a2ce1ac28ebc5c72286061a8eac7db11c5474e01e83caa3a31f0c2cc9168a39f08e48e6c82b10f5472e037851b021247267f185c6a38f422c3fc51c58e8a108c2a051c3876a45840c351c19fc20cca8dfc0e7090d46f63ab855ea37705040c1418d831a070a8dcc6fd236f057c26c51b59186237c3b351758d1645d28d9c03901a146c645a880a9027204c48751af832e15028d6c05b04bd1da63b485c4a35718041e451a982ba061a8d3c7b1076d4696301823ea34706842ae51a18d1612128cfc61f07e946760fe8114a33717ec8ccd14f232f4114334517ba2f612128cac4350155464e2189006a323089c2cd85d2a31f06ac3ab855c8f030f8424846b58f3a13ca357c6b50f021aba8c6c21323171eec1db51898b22174a8c3c6990d75461636286eaa3071ffc43651658b3a45928c0c7bd076d45fe80382a4a2fb00d4122517b884211ea8bcc8c9108545de3de83b720c217128bac0e1090945ce3fe8106a2e3459c359516f91d61aca8b6c09f01ad07160e290850b8945ae43788f6a2d308ac2e95167a24a171a8b2c2270ba5458e83a807ca2c3201c436515fa0ea01ea8aec1930e7e456e24d853ea24b232447a511f91221fe288ac691050d438e39f853e8ed31da4861c8df118542fe8a890b99fc6041a855c2270cd5421e23e84770862169283ac05700b2082a835c1ef119d200608286b1100223da833c6970929418e01880cf20af004c03b504d8d2e1aea81ac3e109e540860708106a03b00d411e500991d61ac242ec85d1199400e09a86d505ad3f1e01c90089f0b00e481a4e618b5a4082677c6f5218527de2879114923b0eac801491b842a421a48cc021209914f62d7853c922f009480e4915873e418a489d06b20cd24462db9124921716bc88f4909875a3982482c4551f0923fe3a4905691f30e9487148f399de27da478c5b5217d232e1cf90b8917f191485548b98b5e41d21dcc39f07710a161d282848b8b16b42e2431787460c5a143c3a5050d21c61cf8fc6876b0e7c1da43b3873e0eca1d8c39f076115062d78540890b16cc242480990e2202204bc871012d21be438886e90bb21c442e485390e2214a422c87110892006438880083df232c0f748119196204244cc8cb1131219646588b88fff232c3ff48079196201a415c86510551fde43287f68fd721943f5484d90ca2132005c8bf00151fd645f87f4914722fc45148eb91e623c244bc8f3112d21064798840915723fc455484f91fe213a458c8ff1161237e4858908916f242c45b48a9921622a242cc90b10b12076489881c8fc7244c3f148b5922622d2456c91311592246489889090af244c42b419991d6066245dc8eb1175218e475886290ab23ac42a488d91f22232430c8f910c11fce47c87f29037241440d47d5920a1f5244ec90511391e2648c878891a724743c448d1922a1e22467c91b0f11207e48b8788903b24443c4464791be191a2f0c8d10bc1206e46785e09033234c2f041ef903a07ba40ac81b03dd202640f81ee8fdb20640f747e3902a07ba0ccc8090331025e3f6809680171f8c00547df8fbe002a3eec7dd00151f663ec800a8fab1f540055159842a16b42e288c3121624248abc7410ecd455623e8444a2a701041e8436d87420db21b7c3a106dd14fe2d7853e89af16c426b44d58b62135226cc5b109b1121e2d984868b8716b42e145bf8b5a16fa2e0c5ad0b8138062628e0082af16dc0ab512f844244ba88ec3a9223917562da85d4a1d70e9c8754d4987523522870c0cb21c1425e30f9096a2a3087c85b505d8f7a417286ac64521a9431607a90c4a1471b54851514f8bf640f282cc3a120b1403e1d4900e9fbf165c7ef4ff1807e3fc214bc3ad052d155e2db8556892316ec248448f8b76123a24ac5bb09290cbe1d5832e86670eac199433587560cd21bdc3a906f50de61d4837889eb16e427a44f38b7213ca278c5b909e10cb61d5832c86630eac19844ed8b7213b2277c5b909dd0efe1d383be8ba316d42e8455f8b6e157a2adc5b70ab515662db85588abb16dc2ae45cf8b6a173a2e6c5b50b99174e2da85d2a29b180c82f514b8c0e42d2811c5b9204540ae1d5902aa29301047f5514788d61a0a8a2c18322872314402c8ff100945067ee841aa137187c84d45478a8e082a40bc81703dd44fe2f586e690a323fc428513d833e075a89dc28b2273028413c484b8c02212a89bc66d0ce617ba0abc1a902ad44d6033861f07ed44ce3a6874705b144c607a80f1003144be2d687bd0b8544b688b86baa25715ec8855129806a43cc2f18240a24f06440e15125835203a410550c38f6a16c488f849b116a22dc489890b118222bc86181e509ad448e3da850f0af633cc890c215119a070c409c8711025442e110910aa23f065c3a2849b0a7d44763a6837a9cc309c41bd4e439cc238fc6db84bd1c85171e2d685c6a237143c27e8a10a23300dc1e751178d2a1a4c2f751158b5a) (ReplayFast.packedGroup 6 0xeac1d6825d0bd2125483e4b3f811202e2574d21b167e2ba45a2d2d7169d2ba657492d716d12ba6574936d26c62d743208b4496bb2ba49b6936f0d862d729b6d2d716a92d8e3ed863096bb00bc9a383ab075a096c12e92d726da004c2f48b5116ba1f5c22283fd10e6150c1e2845716c54dbe57493690bc221fc9b6d34707560eb412d825d25ae011c00985e916a22d5422183fd08fe235a574c02f26d2113431f8ae9056220649b5c82b046d4da69a383ab075a182c308826300b62d42574c44d005e4d1c11d882910f20f141fe82b3a5ae2d42158c3a907560acc1588ae8968b4b5c5a24b3fa4360aee96b8b3e857319041d483ab089a02541e2887310361f5415d82b915d1486e90d93471915486e90d8bd6a6cf17a4131522d804610144148879213e116c226922ca437486c63a536585c6313a90dd21b080a4d9484f521b80421844202804f075a0e9c43d88750fd61f6c038921b0c614d960108ccb08b6113411b922d8c22101402788211052208c3eb87e90fb6235c0388631042e0384354922ca6c70ea41d693618cb202a413e534b97ea0eac1d6934b26bf178c12e535d8d864ad292cd2590c654d6e8f78630a6b3190440d53578c8a10b265eccbd03762ed29aac00d07a14d2e9a58bf4a6a717dc8f89050a6a316cc07381eea69f21fc3ec534d90421f5c46b48a3914620a29a5c3ab075a0f44006825aa693002c414534787560eb430f806704c54d162f4801304c54d0e326906ea68317ec11d904520254cfe03c933d8026034299dc3ad074e0a8299cc05d00f94cde045933590521fd405e43d78c220f5a999c54320dd4cc626d932f80ba0fd2996c0950c8a10ba995c08b01794ca63029024a64f0e2c52a4aab87560eb41d3834115554c9623783d0a6471b24372532187520eac98fc1350daa0b6298ec64d0cf50f3601b83cca63700f41e8531991ca198a98bc233262b4bfc05c531388de0f32002c003000a09b442482c2a62323b4359530f8c0e0902986c3a9075a4bca985c3a9075a4772984c6cb05a54c1e90080bca60b022405e530386c24c063208d9ca5ff1fcc41252fd87560e9c97dc73306ad4be60ea8fcaa5ef1de437452f58ef21bb2979c09d04e94bc6300846b07914bbe202861125db013c1ee52eb8c0a4462974c3fd0c2236c2973c4db21d94b9601992e38256054a970c605158b105488c4ab587560e9c55a833d15894b7e0198605082a0f3a96ec0110489486e07e921aa5b71b2487f49d1867a274296cc3ab074e0d5296bc3ab075a016c12d52d58d1a1ac295bc50b256d4b4e1d08741103947368e68236895312a427a51f78da647da968c7cd22d14b3e11585d4a3f7039c8fd5275843e038493a85c6a59b032c965c22303b94b262038db0a58f0f4c20c52c583561d5c2ad51b58f5e46d2961c0e901d60062912c7c32449460e8c183b8a58306441b6c74106d923c611688f0a57f1c3419a45678f5e159c2e252bd8aca108c7cd52bb845619aa90ec21f24394ae610f85c6862f1bf40af8316a56f057437a84d6a56b20ac40c50c3a1861daa959cfe100320b2419852978d161ac2407c8eb101d416e04e905a9b130d0494b4b1d963a362459952b19546147c53e52a98a364aa26acc1bd037e3562957c62b14414ab60b484f4a3af086c8eb52ab8436061a954c5050a3a2c5a953c21b23514a9637a8720a547056c0ae8a50a52f056c94b52a18336075a7d3caed120a3d9c22d8fa6a53f04cc097820aa53b3e946d7844f1f014a6e3308aa8a533077486e819d04f54a5e3da821b0a3a475a94ac3a9033e082a915c0f70d2e48aa949c19f06fd4a460379216a51f15e48bb528d8d4603e424a519581e64652933c15f24cd4a2e17d90a8a51301040a95251a4a20f12943c64f04f146061109180a35f1d148d75285833e352285dc6cb0dd5402610e90bb0f76422c43383b88ed307f489d837e8b13162433087ad042a47948048768a41720749055281816a4a02941c0e1250308448f28fe30209483e9078104a4ff00c4067527d8bfe1b9a93dc04d04a549e60378186a4ef00cc03c5275890a49ce44b88c6a4d715e410d926aa4e3180c33e526f82520b42936c16909e549ae28891b5a36a170a3b4c7af0ed149a60cf81daa4cf1bf418a5265886e06a42ae526388621e2c3c7855d03fa4012930c8050fd9402646387852011497e01c80cea2b316048ac525d832614fa92dc1fd0ab949663ed85e0a4af00a41e292558172494e3fb887a831b09b4026800b107104f609e818c8fbb22343ee52518c66493e3ed8874a493077c7e881dd24920452926c511225d492e11391dea49300cc0399218a48f3ffc0a951f9875247e2922c03320ea0062921d07500ed490686185c2a47f00dc1e5523d900a21a41dc52278f8219dc913523b8cee1aea91cc03302a548de0d0859103b948d60d5837ca46717942f686eaa463181c11f522f847a08fc007902ea45b447c242522b87ca1252914c5210955489e3bd87970d7548962cc85d2a44705040e05221916e230a90fc2270b36477a90ec0e10209486e35382a8a2cb1f0c8b246cf8d9e1c423f0c0c721191f7e3f087dea3c306448f052198336067400c51e18716478290bc15b030d48560d081dca4271b24876521184160c9414b520f8ffa2052906c8b71125482e47686b0a413067c86f52078c0a))) (q (ReplayFast.packedGroup 6 0x2f861fe83c4969f1124237846b171232f498240b196ce332c15c8cc30bee2fd41588c1d16d20b6c11a88210fae2f7441187db105221e43f48ffb268e322c3088267012e10140278b4f0c6218cc1ed807118ea1ecc3458461016222fc651426797ea099c6044b678cba2d9a5e8c235177b411433242b1812e0ac45de846f16cf1e943c986bb16cd2d2e03890e70c610ac663a8bd10572330c2fb82b1239a2d3a158cbd10572330c2fb8bf5056208ec1718b4a85630ae466185f7012e11245fa9347105221e415883c497a32f445fa4bdd857200bc63a82b9004e025c2378b8897a34b5c15c802116ad2f2620e83ce969f0ae4010809708922d3c1e2400586c200125e0c60920bd2ef65fa92d721124cea5c2cb7326c62e125d8c6110c610ae615c8bd697473fdc2164839a60620e43fa930485730ae45fa4b67875a0e9c1514b4f97ea4d1c5a74b558d9212ba5a8c76126812d3e1ff8c8a968b0ba411c4ae98112022c602936318dd025e5fa82b9012d2b5643a87db068236c215cc3ab075a4d7c15c4abf8bd21a0a15cc3ab075a096c006824084cf0ea41d583ad04ee4d1413a4097a696025c104c2090bee17d45e64209990617f45f44097812e330a102c8510fd9025e5fa934b012e08141048c29268e0eac1d682670e2617fc36f8abf18d62ba415c84050bd22d3c02d8262957f00bc11c82b310461f6c55f840b15aa18da55fd34707560eb49b48b510c5e016c35382630bd219ea459c89711650ae69a38c6b0c222afc33d88230d4e1f6c317426797ea4d2c9a382b904cd2ba65fa9347269631ac3088abf10461f6c3188ad58d4e1a0255fc3ab075a08e40108b4f0d06016c9b3426797ea4d2c04b82091852099c55ec8dd105608d2133cbf526964d1c1338c6b0c2218c45fa934b012e082461485ff0d4e081421386db0ef219fc3cd83a903fe0eac1d685e90c9a193c1318c6f0aba3014023801500b6025425882d9169e08d463d8c1300422084555c1230fa9109e2ff86e50bda19ea133cbf52696025c102820918524d1c01782391052209c43c8863078a2aac9858c0704ce2ec417f8427182e314c64c83610b0a160c1cc42678bfe12fc2638c9119321b241334aab97ea4d2c04b802f041230a411c88210fae18441598631155612fc3d986a717ea4d2c104865d07560eb455d8263008e0f6c1ee868b0d6223bc45892b69577178c2f4867e95572fd49a582091852025c1598611005e08e441487e910421f5c32e8aab25ae2d5a55ac3a9075604a416c4aab8f66013c03883db07ba13fc10b868b01621d0c1a48aaa8e870574952868fa02e060a058d2d5107623e204bc209040a2f3461480970161191e326907c884f17fc1d583ad0ef232b437242bb8bfe099e3bc86e481630eac1d388f306b62f1204bc097060a1ccc5d184c517c1025e389934717a22fa432e8bc50db20aec1fe86110046013c974817711aa236c5d187d7108e1fa443c82ff07b60f7403883c517822f2407084cf21da2f74361812310360b0c3ea868f04ce109c3a183630162025c32349d18a8612aa102c209040a2f345f28209040a30a49a392d717a22f345f483fd178a106455a442593a22732159c02f185a08e2102c20918524d1c5a28205041230a49a38ae905664c2c26284c7180e325464c8abd16a90ace159842516cd0ace55d81770566313255ec73325ed0ace1d583a702f20d5c3998cdc840b0824614934718c22ba4159806b157e0ffc55d8bbd040a4bf46268abd26163032102c2050f4213cc20d8cdd15aa13449098cd6957b2af46344abb805e17fc1d583a718ba08e43bc88230fb64ba438983570dd62aec3648c490976311255fc06b15d217fc61493470752327c205930b180e2d5419b92fd185e308c20d8abe96ab4d1c61b8c53157b0ea41d583a706c22af419e8ab085674d1c5b38b5505652d9e96b8b6696ab10946304abf86c22afa212c3fd26d200bc2ff879b03fe0eac1d68239104220a441187d710f21f6c1e292e90e261ba437587790bd61af42f686c904c6206c2ad80470026016c1ed8445084a2d52630d347168b31ac6418b450c220eac1d38021080a08e441187db0c661c4c55d83571865317630885ff080a08e441187db0c6218cc35387130cf61b9e2f686e698530b6c5b48c29179a4d946094c2998520b6c5b48bc118ba2f145f2c5ff25fa2f84617877909822f9262ec2dd179130a616d8ae905c60b7c2ff8c23185130be1d583ad195a1bb2615c00d002a054a614cc2f25fa318425b86ed0d923172611c779185e319497e84c118c12d2e96b8b4a95d32da49a38ae9185600bc11b85ff10461f6c97487130dd61ba43648779184612ec6144c2d90461f6c9744b4787520eac1d68ce104b508261d483ab075a08246618b47185a338600a82d9195b17ac12e4c2d87560eb412d4b47a68e0eac1d68c13182e2f04616825b005e016c5a3922d046d2da61d483ab075a0b4c16885eb002a098a5aec3a907564c246094ae987520eac9848c1685730ae4635840516890ae69a382b187fa102c1594209a68e0ea41d583ad15d2320c64f8be919c24b5c5b383ff04122e6c22d909f10e621ec415914f0562096c12e80130bd2182c13e881b0c823032104d347193e0ffc027802f07560eb41048cad04ba0ea41d685e90c160ae4606809d04f908269a387a50412) (q (ReplayFast.packedGroup 6 0x22c17180bd25fe4e1264ec3c508160ff42038c8f16b6449465d4bd3804e17dc9b54bbf8c2618445df913517a52f865f08c9d17b509f636582ff04f9428e9b880bc97c3331c5f090a305ee1b2c13e538d84421ef41dc9061225d428e103879f06663f525f0d0a326be16e42dd91350b7216dc4de89bb17c2126c6544be18bee009c11b882910f216dc4de85bb1372108c63c8be1191d494e92983c497670ba44d64ba78b7216ec3098611174e44d45d94c898b6a16e42954bf38b7216ec309861117e644d4644538ba33e32d28e4c899090944962dc85bb224931b6070821f2392041a5f7c5b90b76184c3088bef226a31b264bc1dd02992ff62dc85bb17fa44d464b538980664a2e02d807c993b180c9454bff8b7216ec309861117fe44d464e53878c9e19f24b4cca7198243c44b48537196925a605681f9040216dc9c381dd12d14e1e2da85b7270d098e144826297772eec0df8baaa70f15ec54e53858bee40f29c1c36121a94e06365812905fe0b5a9bfc3191fa94df62fe8972a6f7119466e537991fa207a9bbc303047d4dd602a861507b54c9601e860126494dce693872480a7014c3ea5371835e05423f6c8b10fd94dbe0ae821b0a0a1ebc9b6d1450b8542be02e90aea6d318fc228853708512afe2f18abea6cf16d42db877908e216829b2c46f22914d7e235934b8c02454a9a3c5b70b764d160548659088d4d0e36582d6a67f117c97e533b8eb61692999c013019d4c862da85b70b414bf62db85bb088210fc00785e507a1428e2dc85b721454b560098446a55b04a40a9521b801e111a8fac6cb0dd9467607391f4a2df114c0dd8992a24b104c66150ff842a42a42e24b9d973a0ee2854d1250d652e768b7886a96db2e745ca8b6d199712dc8cf8b9096db2db45ce84c5172932f62858ae0973b2e7487f8b6c973b46745ce85ff197a00bc8548b6e997b332c2fa85b50b7207e410085b702a214b40ee87130ef232f42d088db089221e41e2519f8b7216dc85d519da33a00bc0168b6f060e2db28cec2db173a17d487f8b6d21ee1c4c65e830711ba2dbc4158238a1ff12fc5c890f18d9243c285dc12b0959411e389852c9fef16d42dc8fef8e6614b2670c03521d12e0e38990f696e32e0c89a8b7099bb16dc2dd8cd78c9a10fa665c5b90b760fe420583fd16762e0c661c05d07e132f62fa85b90b764ba45c1913516e2184c31983f908160fc402e8b3a8ed71ebc3b54cb18dea05743db8349077221a440288b111fa061c26c84050e4932b63ab81ab06fd327e033919e99331f1c39b4c958f82411a648d24f0c61322e38e863299074a7c2574c7b83e2467263ac7c922d131ae02a825098d317b413d4c65a58a111a630c79d0d7531763a5855698a7193c3414c4d8c9e19fa624c289250d31163268442986f09e460ec5e904bd2f5e32c8444973f47bc11b47df8fbe0b0a036c06d016d048604584550171021e09080870fa92e6e2998b850f8e1e9a5cbc5a1034216a25c9c5a10b522e3e0d0855e970b14cc381852a885b022c31f842c96eb1844202804f07b52dce18c826096d7184c93d4b378c221014319442d88aa10b2577c4cf0e2614ba557c45b07892ab605380a906fd260638792ac92eb0fbc1fb805d083d25ce017823a90c3022c31f84551fde10b235fc23b0732218441245df82460b8c161828104750e7617f90ba8623005c06b42b98d92150c87f4281908e208208fc11f18ad09f63bc81b78bfe1bb208fcbd7056207dc0ff81b716fe2dd45b581d7005e17f4171811b047620844148827104a208c415884710f2218c47287db05020c2418882c30bba1af408f8b9f04fa1c4c3998b9325922e6a13ec5ff05761b945cb875b037a0e6208fc84702360b0c35e85df057a3fec59b809707520eb408f8b73170a113415c83c50cca1d6c2628b930e661b942f2827d1736020c31587d504922ab2188c11b07560eb41d3836116e62e141ce84bf098e13145c78b9717261b2439982bb173e0ae41c28973062226021cec361170a2dcc08d83ab075a0e9c0de838b07062e5c15c8b9f0ef22bbc5578311856e092a15cc44d0c7e19a2125c09707520eb41254281812e25d4186828116f1092e125824910321f5431c808304f90a061d583a7098a4bec5c941b785620ae208fc863066e046c04b839d06c219040db82c3057a09a4136875f0eba1afc18882830502024446781ef041e047a0dbc11b012e0e741b0864104d209b4161839707320af433182830502024435f86c10f7606dc188906a85730ae460e4c2f80120b0a0ccc64d0d05047e1b08863072a08643d883b910da219c0f7881d023e024439f819885730ae41b08c2d875226c2614c385146d308e39986ea982f1ccc37449cf86c2273a606c46726653026161884d1031240e3db8721120621bc1dc4c078f6e0ee25fac39114c52fa601c8be58256053a559c5e5156317b4372497587520eac1d38ab115660e0c4ba4bdd87520eac36582fd05a52ed67f3825096d3004400b80d296cf004c0694b5780624cfa5a7c011002e034255ac5e70bda1a0a158c3ab1faa2ed41588c7485734c3460442b1a64212fc658426788d24d0a058c3ad074e0aa204bcb6705620ae466185f7012e11245fa934707560eb41338c8b199630745b482db046a20a43fa887917ba02c45ab805b04c617ac55a8b4f18ea) (ReplayFast.packedGroup 6 0x181c5f54b6196c22f0c1778c1096c30b9c1728bca827704ec5b090f1179e0bbc1768bdf18fa30d425c8ff718fd2f7e87884bf18bd2f3e8788b610bee2efc2da85b9179e131425f8cd3208e0aca5e7c13b18f12d865e790f117be181c5f98b73188e05dc5b04bf38c0e4dda5e7c13b177e12fc25c8bcf18fe2fbc1e985b50b7210642954bf18c0e0c0c6114bef8c0e2dca09dc60502762b1465d84b916cb43c465a413b977e2d945f7902516b604e4672933f17b6013c20285f712d205e40a2813b0472208441187d50fb618cc38990f71956022c5ca4befa1e22fbc6604bd3910a20a25b2cbbf07a6010c1e7841d21e208c41e081390b6a16e45fd852d04861b7c5f88bd3097a2d925f8c5b503f208042db932903ae16925b2cc4b02ee2d925e9cbd302ee311a5f7c4bd19692fb687486ba979318240218bc897d70c0c1224bbf8b7616e45fc9135191d2dce01a824096db0c0c80e4b538062043c03d49698c16184c308896916da2d4c8578b73272a2efc5f58bfd17e52fae30586130c222db45a990af16e62fac6408bec97d742bc5f74b738c2618445b68b5312d20b6c3058bf116e640745df4b7385ce0bb45f98b7317d92db65b68bea97fb0b8c62a4bf38b7216ec5f94beb8c22184c5fe8ff70c22184c4b482070b721e7c2dd8bed19264e545dc8bbf05be320489a83331faa2faa649c6110c2605dc5f64c8192d218449ca8bbf05d2315261cc03725152ffe1a7852c97f70c0c12149698c22184c5b68bfd1fee25a25f7cbf116e7016c5b94ba7860a2dc60ea815096db184430990f116e22db425b8bee96e3184430990f116da12e425a883917fe4ca45b849698c22184c4b48bfd174e20e45b88bfb16da12d425b8bff26522fba60cc1d50b452fee5d3919f17712fce60c913517d52e9e4b486110c262ff40bd8bec96db16e42dd8bfb226a324a5a1c60705fa45f24b4c6130c222fb44b48ba7168618446474b438c2616e42dd9135224a05dc5a14b538b7216ec5a99135168525a6309861102724e545df883916e216d42dc852b07f22db44b48bf3005e00845f7840f25be2d4a5f9c3f90c22175c11c882910f22fcc5f7840f191d2fce2eb85b70b760f14224844d21222fca5f6c5b90b7630e489a8bec96e316e42dd8b7098cf0bdc9564c259fce1f9260ac2f702522f9e01c8152977f16e42dd8bbe96f72ee49ca8839233e2dec5ef8b6f26ca4d9c5e784bb17cd2e6604e827896f72ee45b68b7b17324d9c60a8c4b05d2319a60ad36526ce32048cf8cd51fee12dc66d4b99977220e49648b9896f72db45dc883916f64e6460a85b704ce158466385f7233e31f4654802f078a21cc7f3939f198e467c3cc820118be0b8c61293811faa0dfc18583190c9e02745fd82790c2609fc127539f988e0ba462f4c1596f64e7c25d8c14a73f2dec5b68bb910724e6401c82db21ee1ccc0a9812917232e4416f82e918212e4661882e3181d2dee5b68bb9233e20e4020936517224e845bd90f6a73b1fac4434b7b85b61ccc5bd815305be04a45bb4b6d977220e45b6939e982b12d463f4b6da73a1c4c41c8cc70b6e2db4133802f0bee08e4414882310f21f6c1e2863308922fcc60a844b17fd4e8625a8b94997b147465e539da73a2ee441c939f971a4d9463c539d998e17dc5dc919f107216dc0178b6d0472099c4148879078a112460a8ca9097612dc87b8cda995333542258ca8a7332db45c05393821e0c149cd537b80b6412e018904aa6e30c6416953138c0200f4989536b8b6e16ec04f8446a6b300f41e753478b6e16ec2319090a67710041fe8c7ea64320e45c652c996da4d7c5c0524f8be64d6281fc30d049d327601d930e9813048c3618c08992f005c007814e98a306fc05e4839977220e49b54c21a49e36c2605c4072592300692783c4860318241804bbb8c2640fa5d7c03f047920e65d78839199d25a62dc85bb0c26184460048e9809a246241ccbb9177625a441c85b70b76110400b800f198e23a422e845b19824cfc63c48e9804e23a441487f5260a06bc6058c5a91d3190401385f7015a07e4100914f05b623a4334875b2642325a474c8e70fea4c140d7814c90732eec3208027198e17dc2248839035e4c143f787f70fea3fec4748829260219a48a7838918b520e64b48bbb18b611249a3879904020dfc0138cc7181620e49c08c20981719042fb85b50b6e06fc605866926763302605c8e111d23fec4159301070e453a5ddc969268e302a5d7c96919ba11240138cc70bee2eec43d8c9d175d2eee2db89690b76193422380170106003c66e844926f6009c66387f7105602f49c282db035e05345dd4baf8b6e25a42dd864d088e005c041800f19ba11849bd8cc7175e320462887f510524e1416d815298a3112401380bd037e31425e9cbdf18fa2d843048ac492d325a45dc8bd3272a333c66385f326e2329c045863f08aa4e4c9cc8bdaa72716d42db8829104a1fd49c9539b806643e40a95399999e331c2f99371046d4e5e205909ea72b452c5dc539391ca02f43349391835e4cea9c7c613009a09429b8c02726d7452c5ed4ca18bee08da600cca1226a300256ac40b15a92f4e4b48bb917a62f845ed4c718c9e09ea60ac5b50b6e1de42d04be1807e43a25e9cbe126be331c2da85b70bee009c3bc85a10b4a11240d78bd310f632746388c1518a2)))) (q (q (ReplayFast.packedGroup 6 0x1ab63d986aca863058c2585047802e0674823542f9d660ff47564cdf99be38f2a16c15b23ad50ae1638d48a8530b1c6a481fb0669509e0ad83148fb301c43f387d8a84b15742ab81a5095d508e8b08c92a8431bd426c4d918f72171a58bc21b162d34d66c88d34a83f340c71e840b1cb550763089352a8373ffc0b552a58dee0d043924a518e424a9437b8a50a8330f843525261a4c2060aa0bc13104153c0e0778f02a0371bdc0ad901a905f1ee4417541586860cf45194f038136027c65493f3092135d67818d7b1ae611346ba54138c2a0f7aa08c1ab034612c2a07c021258210140278906a81b05a4199540b8a461cda5dacbb51041502600a8078a80f35147dd84051f25501628d92b8a39b00bc8e65319a6322092635c61518d5500e0f984f2a2f7232444c85bf0b8e15840f3917aa8034a7c25851cda39a4e929ffc027204e2cfa97fc0270176409e97f8236900f409c21741e5805608da0c4c7271202201c0c2c18903ca06129fec1e90385421623d89b6838f16048f29085038d45663d79158a38708648e153fb88da0f2a729d0030669359e7238d67089e394a9b9c7b526e54fe6033825ea7c71ccc1ae529180c64f8a80cc6f720324a429fbc04d21414fd6309938f105b20b43184487843e121c93985c69a6b353469a8d2ca7e7019427183f4a7e323f439053ef801e4fb6009807ca7d7016c02c8334a7d31ed410d851d0b8d4cce0069332a7cf0d0c4d953e5868e26b2442c44d213d20be28d91d684a320bc12848319062221482753e3863e09829e9c22127a54f86540834914c94f7e3eb83dca78b1ecc9e253dd803e34029edc341135d4f66524866114754f5e8a285c6a7ab05140c1512f935e0d044e14871a25e418443853d38f7a47b443853d1a1ce01c29e7c017019d4f3694f84b2a6e714649b985c6a7971ccc29940bf937e14144dd40bb817e000c05d50a1804601c4850909ea793349c2e353c7833e0df29bcd3790e494f1637b86ad8d5a1c9471dc8fd11dd298e71d838f0702298a71dca55071229ca6c0c9b3138a0e144d84d7d9b0211346be4d619ac238ec22a8d5c9ac3116c2268d60a787113c6c353c1813a034a9dfca9114b24ef61c28a66a77704b416a4c25984a01c29dcc03101a54ede11181d6a76b09fc9c753b380ba0fca9d8c13105a9324664883c4a75f271449f8391136523ee47d8720a75b004c13c53ab814a09e2605c5f518152f462fd8bd08bbf1b0c2ef4c83a1e2320a3a1c50b0e85472e10b91caa06717e481953998e0e4e6258bc563162d31460448c509963141c658522d8bf248b2159c5f5056549ae3d7926aa523085c9484cef8a0633ba8acc38922b143f696b90fca15b0eb48564b338a2e2cca9d4c10f24fd4d46013823697d700ac5f54c958752325296cc30525b147f61d29350a38b039c8fe4197832e47128aec56f22b914f62b7853ca74b17f49d252c180423282254c7070951469e1c592c0a313089c8c442138426469a91bc227246d479610a91e492131d5448448718f7a21c29d3c0ef20cd3f7e2db8fdea74b00bc1e253a38c22184c74653978bea4e5a9d0c03d08c645b27f9c0891fe54e7e2a1844480db022c03687d4a7331a1400c83e909e549362b1924ca493088c92453778066181420883cea6d7017420990e492e717d44b9526d8e1e49b29b3c6cb05f21baa18ac6f706294d1e2e2933fa4e6121a99dc1a10ab54b7e11385cea59301941f852638ca2111a8bec5950961440630b83f2a15f01841054dcda15e37341718dbca15f0bbc1728e1ca08f054c0ec4cd5844603ac1054cd3a08e334c66a84051ee1334e6698d2aa08f411c6698d28a08f33547ae4cdf87fa392266dc61304a1335620583ff1f21334e6a183fd1a65332e17b81da8a1b276428689d2995747dc16b4ca98b7603bc1054c938432060a640c61f2101134e28184d298ff14442bd8e0698fb05040a2897692f70e041c1897a9667144427f8b3285e30abc1784c5f8cb202a42cf85970889315634d85ee9897163421892630ba607c40fa855d0f2e401248ac7bd1229311e070868b090d174611687d10ba12fe636586e497bf029c2a58444977f027413d4b7b8446032c8524b39844a0efa58bc4f9121648842e047e9842a070a269c7b5254904ee304910081c7311c07190f109a64ca409d417d8c0a4c6a09dccc1096a32d2071c0e3177e25a42db85bb267605f42fa813b10724e545dc8b7b233e1fa458b8b9517c6337c6698c27005e1b0c59c881b10e60f14224844d212232aa59cc6390c7e4dac6554b1782762ee441c817d1996038c5df933b0b6a16e458b8b158a2213fc58a4b17977e2fe41e9937b08351fa65df83d301c604ec5dc8bf91faa0c648cf84170f3e1e4439b933b197616e4621871d162e134465a45ab85f20b52269c0e3197505f609d80e318fe2efc41c8bb91702467c63e84d118fe2efc99d8bf907a616d42dc937b0836144458a40e397be31e409d8bbf18aa10145bd8ccf0c0a2ee48a484491fee20e45df8c55009e101462590f112d216ac65a8c4317b62ce45c68021204a4d1c6608ca70c7e14dc650882110521f5c43e87e907ba10bc03884d3012605f490780e316e931569708b5a989704ec9ca4bdf97be311e09d9320986b4a945fec8ad11f52fae176823897bf2efc1e08bf907a632249bd8418979f) (q (ReplayFast.packedGroup 6 0x4c5e0449316aa8f00bc67ac02b19e955162fd8238aa8717f49ff55418c82022490180b8aa7b013ca9e553f80564d02a9ec0710fca1f9c3eb882307ba175c11c8e5a9c2317e4011909f299e21ec027804d105608e4708553b809e013474655398dc64782a9bc7b32961535610c94d4aa671b8ca9955358f2e1e3c3bd55338db63152854c7b9215154c6845919ca9130524a44552f8a3a2a3a8b3c7b90436459aa6ac21b29a954b61c18a588a8f1e943d1902302d2151aa95cceb273a364a530d29f095925b6530896caa53364431590a8aa4f18ac35948118f2e1e3c40854798f3a185ca3c94dca9b318ac7d942cf8d360b3ca6c54018f4a1e8ca0054d98f4a1a6c34f906f1e06124406b93f300225362a92c5f727fd4ac628892b0aa471eec1dc55218bfa4732a8fc4f3163947b68f6905c859f3154167949caa3b1ee48b355178196167c63d92cc98ff050463f5223841e488a8c0c30503bd418611087bd0b8e41848c0496baa2e25aaa8dc471022954668b5918a94c30e0c53055178706297a5c7c419083e2e3c296550b818603247f0549da23a52746a4541983e6080c08a53c98f761ac29d8c41929da107a4c2d3b1070a0e444c253b195fe0e0c4d451e18db6367a42ed1e510ba47827d3c4f72a153da62278f16971f185ca0c4aed86fe4ec41bd42f1909e0bc2281cb8f0b41134e3da85032792134a0e2c21f038924165768fa7120a117422c8f68838b02d42bf81c4aa2b166423e5513a0062602a88c05504a5543e1a3851d291954361f084f4aa171dfc58e550980620342a83c49b1bfd248e10c820f124554166e88ecb05ce387aa81c1451bf9540646f8762a9ff04d425854c1858e53041be5403a80619aaa09c055282501e60188078a9fb1ebc9a354fb87da01a2a7ccf6d1f6a11347cc533d801a4cf2a70cd3f29c23c72a7bc3fd176153d658e8f1ca9e705a42974afb8a663c724c4c98915ee0e2c586498395f626641c2898295f750d41c18afa9e8b36147a2844f1e6d53c626d8418a9df185c1fb54ed87c214b2a75cfe716d553a60778490a9cf03ac03452a98042241c1194d3b9a0a34ec6a78d2d0bf64aa2a72cd3f1f1a10147d954e39a7e3db42058fb2a9c305dc6fb54df802e0b5aa6ec61707dd536e075816500d153462f194d0a9b306b465452a9889a473258ed2a91639535e22690a09d1f184c74754d5841e2622a69cf6d1f5212ec7d854d18bca1a92a67c5f9214153363288442a997026c04c820aa99300f406754c780c20fcaa62c65304f1530e052820a838f08540e349f78dee27daa60c1fb066152fe006801301ad52f601c80d7002e053aa57c341295d52ee2ce92d0a9730d24a5c4a2b9456200aa5cc51711955136288857b28993d7e3da8f5ea96f15a40c98e60a963145ca5854b59c761c8aa59c65304ed52c60a094b0a8ff057437a8517068e51faa58c20f06821a3aa57c7ab041e145c0a0868ea95b14cc27954ab882a11caa54c57f1235529e8a281e92247050489153f18dee4fc2a52c975082d528e90489b0a6db1ebc9b643d587aa171c93991bea7fb04a497c48718af221c2515c1930fc5202e40588b51171234606f8a2a902316743bd47458bd617b435241978b66065c3a288d0876b083c40883b49197050410c83910b0e232c408c86910da201440893fc8d1f056c37b868ea9430d0c5235235859e48d24afc95f12b60e0c51a495f871a0e044af549f86620cbc0b2825ea7570dec9d5837ca93b069c13c548d8f5e04fc2c0948ca937145c2888aa2a5a71bd496954998a4649b2a4bc191070e4322a4ac52725754db610d8511028a15e49b654938c9219f2a48c19f058e0df2a47c6531731349e6938722a91b083c2e188c51186201440693fda7fa060a7afcf5f0b85522e1e983c10835234645b88d0a9131e943d181cb02964b0c105547d8c9219fa62ac69f18a94f0e2bd81410b823d1e8a181809e7b05a4a3e89809c0b3d1c9e18f3c9be3381425b8df0a90f166c8b454858f4a1e8c7ff814ea9070e4c4b044fb89f629e427e8a80a903145c28a8a80a8ff0514347547d8daa0cd2a3dc039029d51e627884ed02ce0fcaa3bc00d0026073406b547585960cc28a2c511043605048a28cf28a270fdc032833489f713ec2898a98831305140c454738c5627023bfc68509e51c9e36486ea8e471c9c3bf8722a8e30684258546f8b261572a36c57728d715e45484f5f918a230c47e88df0e421e0c7af543189e650c42765469895e157aa33cfb31eda0ff47c6520d9622147c59451c5832e48348e248138436056ca2641c38e7e064c3b38813038551960ae91c2a8c701ac9634871871e21c2a30cf211e220ff4782545f86920d1c51b545d99a626d2a2dc59f0ef5468e2cb91a28d1f1a3c3905459827e071aa2bc7b50b8d515646294539156132aa28c017002a03eaa27c5210ba951368a285c0a8970b1c81554499d82102c756544782d20cd2a22c22d2449490609f839323ca160446288c3100a20340c081e90fd1071e1c981c68ed749043b5544382be135a861c58123ca0e4c8615441828205144ad5121a2421712a1fc21b042e24aa9cec04f25de4e7403853c58c564f12a1ecceb1b4e102c6c5543b906231aa417c15b105d50e63d785790b8550de24d84d699bf337c72d5043a086061aa1ac581072221c2a19c52124d9) (ReplayFast.packedGroup 6 0x61c8b083b0a2e3185c24493b2a067016cab847a388963662075d03301b20cdc3c78415082603ac1148353021a1b8c36d877928fa46042e984750a5a45c43d287a309be50042a8820aa2e31e7427a8159127e26fc4e187b5228902de41487f5016d03ae075822b0f1e1de42e940eb81b201cc3ce86df2aee03aa8b5c02d005e36e2819c10f01b13e1e47991e081b3557c06c4e7185ea0cd2736c22b214927b60c9819113d934c630c825c81d70be407549ff93de280419f89dc93ef34c4a91468f858e4472075c35b288e14b206cc0d901d6343473686df01d634343478687136a26cc4e089c3137e1eec3158519044245c2075c6df0d1e39c411489ff0dc60364a9a834d0ac227dc8e889b50792045485280eb19a527de4da89c1138626fc4d7862b043627da75bc9ef122a27f2075c0eb22013ad62fb8405009e241a753c9f1067a277a1dac1410769392e50689f1067e277a6bfc9b30692270a347c68f1a1a5582680c15b19cb08540a0944c971f116c81948118ca652cc17c949c8d1f1b7c347878f25760364680941913fe1e7475382f9066a54d42b083372936368c7258f4a8d1f03644ff833709ee2e3c11585271022045407682a3069a270449f89af1386083c0a087b30d1d2e3e36f84f701b23404a0c89ff2a6a158419b83f905b603f43ce86e31d4e1b6c17c8305060655cc19a8229022a14b42678b8f081e33946bf8e4b2a56369a725c93f135e26fc0dc88129aff38c47a785f72ac92e3e63d9419008a106496184db026d27fe3c78d7f257627fc686879d171e35fc36f80d91a02392c8f049ff9afe1e3c95d86df13fd3a9e111941918f64edca4481dc93ff39c41148d7f171e197406c86870f3a506408a90a501d644042798b1d29ca27f44ff955722cd25ae4b58a6c9ce303643ce94191a020d6c17c83349cdb08ac1518e4d81da0452725d4192ad1365e698918a9b2b5344a3e4d7faab247445c7955c996308646584d31a2d64f225c7cb8f0c92036469886010db655cc20e82990452185c85286a49abf02549ab4d31971e107a4b6c96d14dd34861b085de82af055c6224b8f89ee0fe4324865d01b20b6c07e87970d0e31ec68086e30db61b7c3bc867f259a11248e89573053208a48758b8f022a14b41828303081e118489d84cf0aba3484674895322ce2552690cce51a423394a9e8e4d1d6e4c5c6cb4d219a424e746988d5f037e254c6b4c56312a1357e6af8d692a9d34c67178ea72a4a35fa690d39d1b2a392c98b8eb49a1b08a48754c25809a3092683c60128f9340630c9477052208a415140d9aabe0362589ca0d069227c206cc7970f1e2c4c06c82cfa6521dea06cc0d9083e0b3a06ccb130f2e1e3c06c8d0108da1dea680c2cf01b203240658b1308921b8c82f83f90eb60b6c07e957508ce1b6c20c86171a4254e4a4785ef0c720a8c1d7822921d6042ca4282f91a6234346808cf129fe341a686d5471a1934c6a6b80211a624e942fe91ce9a6334c42fb85fb1f0d34c601095511cfe39b4aaa8e709a43426c20c40d98dc64c6c06c8b1310221b7c16787a5083214b406080c704460fa4085908c81b31b8c58995752a72523c36d8c55297e417cabc82cf07f21d6c16d80fd0f2e106430b94ef2ace17bc06c84db0b4618e4a5e855f03e2026c15180d7075e43ac00d82f92af634346808d0720f240ca686cd0d20f2344e9d2887b10564df2686cd211a62343468985fb2aab0d84aaa557baaf6535e71e94d71cd717e42fa8e6aa9af384c72e8e4f009a535aabdd57b2afb17dc2fd85fd1f0d55eeaa88e891b8612fc74955798c3255e41119476aaf352fcabbd5392ae155d65899534aae7367c15155718c32097aab7ce5d089a393a84cc61921312c4e371947d08de0b3c20c86170c922c4aab6c61326a5151e3d287a3253e12c42a384aeaad713d42965569866623ca188c0110621559e8b28521297e53baab2cd231c625544741556383563522a3cc5f711d10b3eaaf82cea3c34ac478e4d3b8dc62c4e36d85ee859f0b3c371905e859f54cc16791e123a2044407e86e30db6367c3c787970ef6119c23685930dbe1b6cab1844905b60a8c58992b128f234eaab1c61928ed5586a9c82a2859f0b3caafc6e327e71b6c88b501f8a3626fa167d5392abe0b3c8f081110f1e0a8c37190eb203e0d4c1a686db256254cc9f9907728f234d44da53f3a56252fc8808d3527e5557e167955ca21726fc88589b2aabb1b7c29942cfaa720b3c3c781112576478440882a321d61ccc1a693f3940227fc4a5953713b90b3e3c781110ba64aec8e9810b059e1a8435193f319a50b3e3c781110ba6163c8f091d3257620440858cd30c2e1b8c16793f2aab73c1468d840b1e414786aad867923c25574aad84710196474499286b702220a8c87583532562538c7d889fd0af6252aaaec6df2ab647442994b13a79643aa588cb130a1e2c42aadc6b72ab31924371867eaaaf280428789fca8ef0a44151825d069a43aa9f9c7a50f464fcc880947704155126a248d0eaaab08e44138863072d554e6918f4f08163ccaaa8c04d120d552e026954aaa9f17dc483554d8bf617cc732429385265312aa5c5fb120d55266de81771c49241e01089070471384624480d89a773ed4a728d3b1c223db2a3cd10128f200542584d69809e01346b454ff805a40ca36ac6d529fd))) (q (ReplayFast.packedGroup 6 0x443c487562d8282268ab15c1ab121f1d5c1be43b7921e21bc1db562983ee174ab05d60b082d589e2ff86baac4b18147e4562383e6075ab10c6050791587e34f83eb0929580e2ff9602a06b1e3c3c69034ac17582c1e841a5834a0062b0ec4ef09da080c3ce8494ac37088c852501986824062b0cc48f09221e7410184f4a4b7123c248879724b546f60d591bcac2f13843d3474f8e9e1d4c2f756158d2e4012b09c0ef0929584602083ceac1f136c2a1939f0bda12aab06c28927f1582e01b841cac1300ec06756078f921732b02c64b0c9a155ab01c64d0bdd5806014842b11120f12affc6b70f4d4cc62099330abfb0bec95655fb8b6616bc2d885ad16620f8459755f98f864aea99cc035267157de3e185ccabeb06bc97f55f38d2e57c63e386baabdf027c81c55ed802a053aaf5c41500fd2c662d785ad0b2a166c58c55e9801e01daaf3c09f0072034aaf2c4692bc7027c069442b8b6616bc21555e1821e2d5aaefc05d16a5577604f8018abb71f5c1ec55d98132027c80255d78b6616bc31f842887af16cc2d883d68857022c21555d5806a01f2ae9c46f01a957463eb92eeab9f1f342e655cd8f9a4132ae5c04f07b15726020860108c20f42ae3c6c309490b0636182c0ab8b1c742068636ab8718fc21755c1803a01c2adfc82b25812b56309887315aa3f9c93d55bd8d1615ec87f484381ce210a03dc03500b601eaaddd4b326c24012adcc58f11e156de36b86dd18a956d61d587050f4d406628f901897af02a45eb55b380ce56baad8c7cd0d2e174c0fa8494924f01bc49355af8c3e0fcaad6c70b09e556ae8fb82d28d9b1b4436687a6ab531c1c3d386d109e9569e36386c50f4d569630386ecab4705240a59130a22b039c88a42218f7a08828f6c7bb044308848f655a18e021bfc2f75279877207b4434880524f1567e3278bbea3071f2c1a98b38843b08748c1559d8d46436c249559b8dea142c392503587c240d41018494a307460c08349038dea240aa10c15d0a16508293cc21724f145868b09522ab2f1d2c3a387950a4a1b74a1883e721014ae63dc92b8ab2b0f84946471f8f664ae446288c711fa23ac38f86b38f0e1aca7c3c33721812fb61a4905c823f1f0434b923b01de2fb49d3811f00ba565c34b90050f821aec3368f0f21ca4eda5f6c10f023f565c0778697200a4e9c2dd87c12976088c08a8b7b018e0a7cace8bed0b761a5cacd87c10d76099c05686970f821aec989811f0ce63f7caca84db07564b6464c8f86ab3b1e8430d959d1e1e41bc10595911fbd56763e0864d0d75565e34b87c12b2e1aeaacdc7c111fe1e9c3a5906eab2f4e9c1f183e124561a5c07790050b761f0411186770cda19cc14f85ef2102565c3d383ab0dae56661ad88f3187d565e78787a10d9a1c241058fdf02d6005c22255959fbe02b482f9213023d564e3e086baab2313a403283f4ab1f1c0c279558d8f92149c2e6558b829603340ef55898c9a111aac3c61b0f4d561623c84752b0718041e755818c120f3aabfd0db052d52d631594b52a4d479e8f38334aaf7166c96f557980c20fc2abbd21f054920ee34686b110760a1aa93c7b32a4d210e34891fb10860a1a7c1c8fd0ff53de67c184bd1ef12ac62ff8ab10cf955d636484aaaae7178c2f4867caad301ec02b805d0929559e47882aaaacb0fbc1fa8061200930a651a8c291491558602e807aaa53195421f518b8c9619f2729c7970f161aea42cc7b32a5120f60b4926d20464fe4729436f86ba40aa0f1c83d21162164433836f03c6462aaacd19d23f6210e44c884281c7038c66355578f9219aa9a4d349046543fe3dc90fe928f0e144a35327972e4edc2d4498992924c9c4fc4985930a2622587c7b90f5e2c3aaaaca17143a15d44a94d698af635a2aa7cf05080e3c82677c56319dd39ae2fe8e6a97d307545f44923842e248aa3ac70928e9509e1a094269e7b1c3c79e52358eae48d28dfc691237d551e0109050aa7b17ec9a854958f9252528d1c74b23455036387940ca7f3187c9fc44a982c612a2036c01d00d948461d69210aa731a8c34b82a2a15342a46c8552d9b46395c6fb8f4b03724bfaa44cf23289b35dc22d8f0481b31b6c37180d91a1a557cab9516d8f6a170a7d0cf7d1b56113c7d04f4784363d1a6c4c4591aed151e0ea94bc81d7004400a807c81b3557ca9980d90dbe01ac3c780eb2ac20d3495d8d8881d71b8c2a380d9223203aca9a952d2ab9151ea9985469023119c8b645478f1e522495d80d900ea03ac181953501fa151c36f86e326520f44224956105322044a2645478f1e522495d80d901d654d403586df0db6043408984170c2e25d46c485472045522606c841501d654d4a44952da3a2163c08794ff2a5741cc4db54ff8ca210faa6bca672a5a2592a44c6df01b201aca9c82a3069a36229e1c21b278536264df89af1b12270aa3bd4771eba10047b85477880e0fec7c8531b9e6e344c71940eb81b251dcaac91d1089203ac36f80fd27de4c6c14c9287021e338495893c8a637556433c931aa90b0174880547781d6036407e878f257601d4ab0829906a6043ca3b869f0c9234eaa3bd0e90c92534433f844905f25274a59944da9364f2672b8da31d7a54947d9535787c249b298dc6db2ae54c5e86d847481d71e3c075877922d255728f0c0371095473e0199484a303) (q (ReplayFast.packedGroup 6 0x45a43c687c927d60ccc17b835c94c3043c530924921c92c061a494a094c3298409c82b709ee45942cd90e50a42149c589806b030a200c4568b2d16022c0c584849b256d2cb65968c4f830a086491e4b2d8f621edc5964a6194c243925aec70f0a5d29865ae81cb14c12d768b282b7082a2d7492584490d02043c4894c33860a0d72160c12305810a060918281058130b62fb823496bb075415b85c9082a104c22487a90756089c2da8b5d20e604341058c2d0546419ca7f86ba985b2f5c1d5928d29fe54a414b832b0f4d304e7b8845b1f752f363ce903306652d760ea82b70b92104c22483ab0066459411385b5021a082c3408fe10d6e419c66b80ab0c9e589c3414ae98c9a11123d4c2b716ba01cc29082270f52174c0e585b5021a2ba45c44b7f8432240a575caeb06762b1a5aec5b5044e00cc3d485d303962dfc0868b5d290e459403e805920ea4a549df8c569713506c1054b5d844e1ea42e99487247e2d740ea81cb00660adc5e68523021a2e2422084450bd21a6c9978494971316d403e907503c62e242278ca2980b35dc7b48f04979b089c3d485d3039600cc2da8b7f06b601f44798c3f20e92dfe1d3916296bb0adc5ae852127dd2d7611387a90ba60adc00b80e90026072c2da816b04164fbc574c3a70a4e56623d4c7a9056e17243e48793044e16d42978073021a3ffc0b5820b14c30724924497588ea562423e47a98f5206740fe81fb0f261e34019822712ea4b6c27a497580ba42323d4c793044e16d483a82b70a42439215bc2270b6a4b7c335878d0f260adc4ba8ae903962dfc0b4822722ca555c33592cf214e4b7c2cd82b70f1a25d4b1f8a6115d207542da879303962dfc1018f7b0f5205645e6878b16ba0bfc1be4bcd86b61a0447994891e3a145c5844b5d86b61a040358c05179a2a441c28a5895d3089c335878d056e25d43c985b515d2043c5ae4bcd94ce2a3c479851723852ba6279805d24322ba25bfc4f1041604ac9614a0d941a18ac5054a61a47e0f4420885e72861289622d8e5c92eb4b7c2cd92cf22ca1a044ba40b7804e02dc11d4975944a429c96f859b044e555c15b8bcd14c22dfc589841100e6043c78e82270cd61e34853955706ba0d6c4ba820301da4fe419a82f7041125d685382272aae0d6c335878b06ba524411385b50cd61e4c3c790a7259e555c8b282a32432082c18f82972b3a25d45eec5e30bd61b925d6cf091e4a12fc6ec4b7f88223ed4087909294c3089c96f859b259e555c8b28b23175a16d4113963f25be19ac3c9859b179a28942088b7f17ba03bc5308faf096e3dca602c8f329112f764ba85e9087d2dfe96f859b144a089caab8b23179a10445bf4bcd944a4b7c2cd84170c0a582a5d6c51725362a9a5bfc10f20e52c8e28b84ff16452ba6086820a944b043c96f859b056e089c335878f2c7e28945eb8ae927da1102574d0a7259e03bc24a8c9f052e0a8a512d2cf25be166c8b28681247e089c335878f2aae124c8398cc3247e2dfa15bc2270cd61e3c96f859b259e58fcaab9165001a003c00880c700ea00dc0198a2501da1a0457482b7251a11048398b7f89f6519c53a4ae9844e19ac3c68ae909e62d760fd81d695d3089c335878f25be166cb1f8ae9200e56bc9d982970bd244f413d4ae9888a2f5c2f68297096228ce8118fdc944b4b3c85382a2856f0fc41fa84930bd2111215ad26d27f25032158c3ad0f9a1a643d3424b87560584a0b82498e0a0cc2104d21903ad078e5ee8bcd185a078c1048ae9004e0ac45d68b5d012e0eac173824b049228ca158cbdd179a08240138ae903c630b404b83a9075649bc609824b049228cc16f92d91865092615a82af04924d22125c3ab075a288c1578a24841330b45bf82b1261a082460941e3985a0ac460981e316fe4c34104c2b71809078e16d8bdd179a009c0f182090475078e57483a70756092c52583ad144a0b6c6168bdd179a0ea4410882510fa23946278c0521b64c2c13b8c6f190a18e4b2885fb085a4664ae18665233a0e1439f81e2989f0ac46098c2d056f0d84627424b8562304c16d8c4f185a0adc15a8bdd179a0ea41d683a706c23014985930d04ee32145bf86392ca217ec8a780272332208441583850496289a5eecbdd1826025cb2b8c33061a0eac4d7565786060eb41d382a1203a434c8445655804a06e405e56538bf62ef4a9e56518752436c9868c6f08aa2dfab27c6130c613efe1d483ab05ee0b427c0c3c112253dee7ff92389be337c47058f81097e3efa6f8cdf1098a12e47bd564d8c8219a2900d2012609592e6708114ac9302243ea558180865602af4c0132bd1495692a909e8ed71ebc3b556478c024c72068c463007a03428e6c5fd08124732128d6470bb2175c128826aac8f08dc5da88210bb63fec13551a78bee4b048f78b36976b2ed411b485b8f9e1aea178c2af234e051c178885aa36b160410a91b4ac8b0684113859103b5242e2b6890aa4bb15bc92e564381be483ab20c70309d922be45b88ae945728ac0c1563d875a1a843d3563bac7a18142e785cd03e21f24991963aac7f164496f563d8f86163c2e6563b8ab61e2c2e641a583520692aeec0312bb91d96b1d86ba876f0edc3b2563b8f8e1f043725639a0561b5481156378456173ab1ac40f2c4158ce2ff867aac630d4459c562f869a4302487c1ab237a) (ReplayFast.packedGroup 6 0x11240ef81dd1e1e4524482573381de4012485c51d27d20d044854ecb842a42da19cc38106723b2ab98c65f10355cbe0149304800b1b0c00285dea42b089490a572d913246fab95d4470a5948ee3e0923aae53386c71182e11b715c9e2cc9566ae4b429c15557238b1a111ab90c7c90ba55c7e1018296915f1bf4457571d8d3a0a5ab8dc7b70439171e10d85110b8d3d7e28e8f5eadb31e543c696d906f95c6663d80c724315c5e35194cc857f094c2ee82beae2b136c64f571386fa0de4b88c6571731566e3e3912c97fb566c5fe9420ae1f0a24151570d8e521cbc3d3570b83aa027c8d957098c2617dc31957078e02188259ac56f0b0e15ec59a57059b063d340dd8ddcae070a7c1ad4b9d8f762e72b80cc7b03ad458610c916119255bfe3dc916ca7af1bf49eb56fd8ef21a0ab7dc1f3077d5be63e587c7054d5bde3828332adeb1ebc2e14a2b8b5e050451553f18f6a16fa485d3f1118922be9eb88af1215065e1d087b3032d40663d9862b20315bce10c9522876b1edc1a483b4832f1a2c0cb53d78936510a800d001166d332e112819f199545b610d93d6a287450c8b64691843e42e21eac69107a95bc63e78b38a24f0e2c89356ef83e20dfaa80d50111855bb625c8f769bd312d46f448498d862122322c08b0c8a09b2b75c2010f4d5ba61828152865f1c14197484982460d84161884921a95b9e0cf837890b3216495c56e185d24df2029c08f00a54ad62d885af094947a6013808b23d14a762fd863f256a08ea7d0d29d2dc23d9422a8d8c9b373e846cd8f6508a63632b72d0a70b4952de3d794b6adc31134b7056e3804217ec5de82369b37112c22c8d9aadc3116c6cd56df8c7e113433256dd858e0cbc1968795283522162fc8884aa2317f411b509f8bf21994818909ea4431854a88515d843e041227cc581042a1ebc27c915d2442170ab6dc32104c15b660f883beadaf089487556d5889a3e6a90ec68b2a39216646387fd2439146628c8858ada707ec0f981daada307d414b4fc19f8212fc70651c7a43a471c8ce449781f2125a665c37f06f21e2c6658b38ad9f066c0a481da9acf1b4425544d582ba20144588c93097a13526b0cd611acd5b362c38996ad970d3ca2556c98bfe19faaaac74b096135a66b495548eef1e9c2a7965e8ee31ddc3b887a695b3147c28e8ad8ad8f119480256c5ad820ccab61c2c706b95b0630d870f265d5afe3df852b0e6d5af60538446ad77186c381932ead731a5ca4256b78456555a4edc3430676276ab5ac6490c961e9a955c51d02b60d04955550f8726543a3b5c5110ed55ace36486ec8ed715e43b556b18f7e1cdab57c5430b495ab64df89b3127e270c4e2851d28695aae8038a32ad53075496f552faa5e2a2a373c5e50dcd5a9e44891bea36f110483950438dfa057482191b6826b511c09a9022ad4b1f248554e419c82397c25f8dbcad470d0c27c8870ad43058cb46557d8d9212c2723c79d0f1e1cda21dc0f308753916abe8e6b1c8e17cc722569f8dae1b742f74b639046176c5b14dd98f963762b4ec3ad01e2029c105569b8e061c3c1ac56998c0e0c1c376569784f209d432b837cad2b0c140a856938fb6593ab48c0a908ed5a3e6098da6ad1b1c0c278464788d2191ab45c08b01715a265fc8308ad0f00b41e2568581de03a4221568380525a062fa8613192159fe3e185990b9959f62ff8bf8985f0d84617826c887710ec802567b9aca06ec6e0531d88ca4c723fbc029011202e43f787f71ff621ec13585d9078959e6285815d20865082b3bd49500ed59d634b94eeace703bcb0a56719e0a413c82093a4acdf167c23e566d8f92148c95d5457843e515a26bc6f50a16057434580e1090a22cc26b566b936a59a60378924a88f1c3ca234c21881630849cb56678a861b52b32c30305fa40aa645c613191528ce5199134acc719542a48444acc302a432c8278acbf1b34258565d8a9254a2b2dc6050dd959662249620acaf1124b28c0371fd558fe36494278a8612c292ec49b0f0a4972102c15b040a509a8c6c383231920ce334883321a9544ea89902aa8b71f14a2d55bb84ea03ccadd56318bca17b43765217867a485ab0bc3f9079156be0ed932903ad56762369152a6074c0c1718ffb1042453a765c2af1d95566607195a6a3ff16e48ff54ffa3ee0b62a61c28f04bd13ae27583f69e074a141be87510dd93076115809f09261e3c3d2869f1e064aea0f3c41125d504261448c1d2015040e08181e702111ace3d9886910d623f447586b30e49506e0fd837c9153170c26688a91185505e3848333066a0b2c1ae53ed8b8a48842a053ad8a4e429a96cc56111e14ade3a690bca5371f2c937c229077d2cb613a8277002e2cb291ec3e129d1470e2f185eb0dd9466612e825b0bd24eb247bc7cb1671214e42988f6a2c71f2cb18508d8342468c2cb907703b6077423495e69ed309d405094c29e4b0d34a064dd986a2328e382873698af146c2e34a618a8a12aa3d4cc57056e1f44a4383a70f52459411385b5053e043c5308c8580ea01cc1044a61821e4edc3408a610a5e54ac8478f0f0d361954b0b961298af0adc3998c5698df1a7c9974c578fa22ce2596c5e90bda0b5ca4f4b038daa2602530c415247d1ea611385b50f520eac53090c1021a0d347bd4a618f520eac11385b514c2016c02c90750396))))) (q (q (q (ReplayFast.packedGroup 6 0x331e07197609983038cac34cbb81c657fa65ac0e32e1932ae07195aa992b038cb4e4c8f81c65ad23bbc0e30eed3226071965e8ee3038c3b84b8981c62e2263cc0e3248d318e0718f6898b7038ca7f4c4381c658f2618c0e31ef5092e071824a984f038cad44c1981c632aa608c0e329951b3607186cc981f038cad34be381c6457a5edc0e32b692f3e0718cd49797038c64a4b9b81c62e6a5e3c0e323ed2ee607192949757038c82d4ba981c64a7a5d2c0e324892e5607192109723038c8fc4b8d81c641d25c1c0e31f0923fe07188fe96fb038c8774b7781c643f25b8c0e321612d96071901496b7038c7ff4b4981c63f1a3d3c0e30f4d082e071820a9683038c36693cc95c3038c0e490148b6b038c85783f283f3038c3b687730ce24432071cae119762d9487b87130b6a331c8928c8f03f2038c1598bdb097e4e52570c1f9096e2d924d3c51115c125a698a9384816f06e405b48398062043c2dcd05701a516de8a78027262907e663c90f10b6a4b8465a8cbb03f233049948b8d097220e22dacb5b0b6a04e42dc85b7264116e62248b4116922dc42da85b9134e31e22dcc02101c6010430283cf07f232ec663896916ed16d65b885b519762d0407190f7198e2ee43898969194d16d62da85b907f214ac65d4b7182fe2d225a0cb4117b52d265a08bdb16b600845a480e3198e25a487b8b7119112dde5c1935296e30fe438993528b6f07e466085b50b6e30625a4cb4919752dbe4118b618fb62ec25a4cb4916b50b0e36182c29693310c5d48b49060a2dba5a4c7131692038c663896916c22d360109352969310346634b4197e6310c5ad817727292cf601d8bce96770c0c8d2479f8bd61baa3c8c45b2a41038e071879105b607e46608b3b0f3e316c1778bb910725ba4094815103aa2dda3cfc79f17b52cee3cf879105b607e46608b71169a2d045a482ef167a04a497c883916752dc65b880e30f220b6c0fc8cc116fa2e4441c8bb91fee309c9fe8b949723038c2da85b905de3fbc6314b7d8f3e038c2da85b91fde2f8a5b8c2db16e22d865b0813916dd2dc6663840d12d217dc5b886332b7e23725b8c5b50b72446a5b7c17917711e7e16d9230840f005c13d40e397221e4460782070f3e038c12383331faa2e945c88791181e1b2c16d879f040e038c123833305aa004411e479185b61e4417282e316c307e46609395177220e45b88b6e8f230ab45c88b7d18622d845b68ff70f212df616d8bab03f2330441c8b7116f92f0e006825e9723038c5c8939505c20bac16d8247066e3044303879f040e0ccc36592dd05a92e460718b91066e2e925c8c3370f3e081c123833317212ea62da85b916652e4619b8fd517222f0c16e8bca974b2e945e38ba905d22eaa5e3c2ed05de30c25d2cbc7174a0bac5e54b35861a0b0256ac34313dd0536019814c800b0d8400247998c722efa3c8cb4d02f2318a2ddc62b12ad07e63cc81f90f2215842dd877a934f331c0718ad5272d16ee8788cb5097a16ec4d3846f2641269e25d8c7883f307e42da85b7166a269c2b1856d1351269e2db85b5166a269c2bc89a4994f00ac9a94c87801e005c0a941f98b6e321c0fc8a9f8af2158c54f4201918e1ff48ae41f983f216d42dc85b7152e126c54e41f98ac207e4100938b03b5321e2dd82010ac207e40ee87990f221dec23781db233e31e425d8cb495e30cf457845bb8b6a16ec6438a8a96032c045848347158d321e2db85bb0ac62a22593c5790ac62c9a5d0c15d22d926562bd856313292e062f685e70cfd16ee2dd8ca7089631e45c085bb194e114c9928b8c8b7733742dd4b67801a2d9a5c0c5bb199e114465345bb8b6e16ec84892fd1742321c22e8b809743115c22c8ba0aedf143c679576d875216d43e1874d2b0d0f2e1e583c9001a178c1f9576b8afa2452bb4c5870ecd5bee2c79168a8871bf4a2154c1869a5b64a6083310f165beabb3c7cb2df60922affc6b92bfd5d9633786750bdd5d8e33886792b415d860189242aebf1b8436c85eeaebb04a417f8152a003400497747078e0e058c277575b87ea334aa32c50b28c95d667038e011bd95d5e06f90be989f05046275755a88e0fdaba9c15b02ba20c28c8c7d1232142be03290ae98df39b42498c6f29d21e3c20992ba98df03bc736849318de1242ba8c1ab0eae4b14887837cae9f099c22286550ef55d368b2852cae9723344378becae9303dc00c5747818e4edaba2d3f9200e56ca9f6c193042a4fb285fc21f217d1c1e276926d0e0e0b52a89d5132b665032ba1c2e90469508e0a2834309fe0574a1183b0ae83030c08a52e980824b8a418c831244118de97787d711aa145c97446358c6e175c31a55878c2e561a7f6cfed18d54f5628893d4997b32f4523573f8af21d9a8c0c21923015cdeb9b8476ae7b1c0c2928c98add707fcb75573b8a5a10729e1c5112785062628b8188add300ccb7456c781de5b1a62bc21b18ad566604b9598ac03113cb005511805e5442275c61b09d529863688a60a8df1d2ca3756478bee2faa068c09f01a10ac62da82b0a94f1184b234b0f8f7a2c3a21dc69b08753efe0948fbea243085489041c38aea070a920c215248106261a381888a031ed4a5343d58a020f52a46c393291951661079458a1871ebc861539d880a4e72b9cc6c91905545633b9514ae6f11f42ca8446ae6b) (q (ReplayFast.packedGroup 6 0x29944658962b0a32a44533928f1515613e35d904d24c561362a485a0b09713dc9678b32833311840cc456d8ada2a72c24ca870a0a2a2ab3cca67150e2a3c10c9678b08f091c04b81112996542cbe45845880a340ac21c22b022961061ba820ab07f07740ef8033243160f61f383e92f4d60ee0d28558b073344c718454d8bd606a42a6801903464332c1bc1fb01563f82c1ad219171115fe2b2857f12a15c66b8c81dab06703040639826b0630b1c1bc582fabb20fdac0ec72b303960b61ba813105b160ae339866d2b421db465d58298bfe1b920d4c1a9034e1d62c13c3ab1fc200641058131066960962099706b04717fcbbe5821802e31129b6ca0313ba274c4fe815b26d930062fa8c010c59607e0ad9180b03b323cbaf57d393ea0cf44f1508998f6422485297d2b0372d6c0a7569d971a5a72592c995164a15bc4cb49958aee2652c0cc57b0aee2532c0bca170ae6254a510d50b2831285651089f9142a0d245bf581580260fdabbecc0f0dc956b6bbe852c984f309cad685ee858b048c1624d51805a3542c09c70b0c41354e3858d529b13362478f43cd8c020f32c08c5a512e95c0e1d4820a859f1f0435d8797059d1e4e3c987a50d7520b6309882d16d539c6738970298c31e34630502f801a004c8178240b01f17a41fb56c386665b0c19a580d88c641f2c05c03d27f64b42c04c02f2d01601e970873697872d6ca3d491da516247211ec23f047a178c5e15805888e152c23e5803814e069422358019f263dcc1fe8fbaafff11241e844e589ca14b297cc30525f15ff6a06852eaff7195c13b4e81809e013474057f9a4da2cca563cadf271a2b1abfbc6570f4d3cc64f7822113f935f67988d7ca5fb0ea41b892fcafeb029400c57f384ea5e5463155a981c656a410557f18e1e05a419982f5288d3cc622a8f30afdf0eac0b4870f04160ddc3d357ed82d21c3c1638334afd701a490c4ce78cda19cc84097c699c7338c67355838082560abf4c91f00de252abf3c47d0b1a4d12bf2d7a906695f8e052827a8e4b1ecc39257e1981e1baabefc1771bf95f6e3ca97da98ff27f463f894aafbb323c33e47e181821f82bedc65b2f514bf6105812d25f95f6664787588dcf17fc373867cafaf19e433897a8afab303c93e579580265e52be9c0e307ed5f468158c9e8d9b1b3425757cf886a40127afc21b1ebd5f36270852caf97038c1fa57c980c6096a7b4cf6912095f1ebd487a6af8b038c1f857c38bd612babe0ce472ebe0d52bdfc7bf17b55ef61a7831f0fa608ac10557bb8d320eb43e395a10f4d21764a6885d13d5279e19e89e6af732df413057b78f4e2df4bd48260af6b0c843d34707a0a61c1abd9c64b0ea217babbad1ff0e1617ba6a9c3e70c411dae10d876a9a9f1a641d686732c7933f61d68cc1213933b6bba8cfd02f6353a671cd5319c605ec67657b188ee16549a24ce79aa6339abd7d28d26895abe2d496af08ed5eb666083f2af57346c79084051e215ea638687090bdd5e9e3a797a5834a1572bd1c4e122695e863df872b18865a7abcfc6550f4d3d1e7a38c56af3b1cac39887a6af37364c6c583fd1b4d5e6638887a6af2f193c2f75795802e05aa0c2c517028a0612bc9c8f10a595e465e38fdaaf1f13940b5472d8e5a1cd43d3578d8da61d62bc5c0d929255e266609136af0f00a464857859c023d5c2638de087bb00041ee57839e663d3c1fe8f3ea85f50bc760507fa0fe1a0abc0cd231e9e101479f577f991e1dc4341577d8832138c20f577ba02241cabbcc09d2e2609d2b6dc61d2db55dde0118c90aeeb05fc0bb8e0aaee7091c04b8bc7064e323c2f7565facbe3ccabb8c1a304155d8613092191fc2082aba5c1fd2e1b07d40ed56fd83a6073410556b58bba18c2b59c47f20215a760b5820aad1717fcb7e565f9e9a112c7a1563dab422dc2affc773181d56d601e846f01a556ae60785eeab53138c1f84c918bea32425a5c04d0c262d2aad3cc1101a5561e64c95698bfe5682aa4d219041553fe0948018a9970444085820aa9831814b594acf959e2cfa09bc1fd040604daa3bc4390155519e34284f4a79b029c1055395834a156a9c5c12d02d54cd699a8232a04f009c813938a95732b2419e8ab8a717009cb4548078c7e201a990cb3f2c921fba97ecbc705a94b762aa92ab8caa111a2a9c5532dd54a961bb827a90671904419529f9e3e3bd43b08f22a52b397472c87611c61491e04585b6886f069421b80aaa48b491417682df1b9549166ea82e71d9d490e0d39211834600628fcc0a7088947de782817b1bcd46eea3b9466a36b2f3ca5f519fa58604528afd74b27d1449665686d4a237584cab4510d858e5302884d1090c9e11da87ec3e7082d43de2079714a1e344c414b4f0f85125982031c06300be082a34dc1fd211e3c3c34d8494970701640398057170543be089820aa1630dc410550afa81a443a83acb6520b70724105505789e6563c8c2501780662d9280ac0f920cd3ffe28b91ba9fef14743da92a5202e4aaa7f7c0a504153f1e3a0838b23693e16112913c9ef729fc53a866115053da622184410caa156a6d9c5ff036e58c436286c7197619f2682c7030a4a1cda67fc70f02d220f409a80192586069c1054cdd99ba33fc0bf81791b6533fe67f817b19e13376aa48d0499ab17ec11a40e381c642ba667c0e32485) (ReplayFast.packedGroup 6 0x232a4c4cbf51311251e4ac89471291491e1668378919728744fa88cb12a53b5e6e68de11c660b9c76b4b0b8d0a13c2579c455248d261e579898707162c2a4ccc577133149365d48c88933315e42bd8998a3ff1ebca8085c4a3fb35047b7840b1f6d46064b08fc714a943a638196b0a0bb0e3c4e24fffa8be528453846738ce61f0489b908123fd32c688b87a695472a8c1a48a6c99273504614c1771bf12fb64d989c5135a26ecb5189be95075dd43d3495d87662572531ca4921d228da515ca631851258e8c489bc87670ecca418a7292bb61d452148ad9c3639547278e17109238c2433c963150629f4a1a8a64907f1f043bd4803807e57f23dec7952f522dda3d8d5a10eda1e9a3aac0a708811456031825e8937030406380188763068465843a98282257217ac1670fc10a7e1d88b14853b144428a8a7c823f0ea414f89b305ea126c4e287c1023e24fc1c1838d136226b4347874d285603640f881fd2f7e5fbc4e1984b30c5047e24d89c5053e26cc14e89ab05ea52ec08f89bf13721d544d68381068626c482e92092302219a3aac29f1366126c4e294bb137e1d545f686df13851d5624d89c501b252ec4df87c1053e26cc10c83a9075621b443388c9211647f40ae89bb0e1e1e9c3a5924d1379126e1d4829f13660a744d582f5071e0e441c289ad127e26c4111819f29220b1c3c587970eae1d541bc9713137a44ec13296612fde44f486e9673137604e42b089b9093613fc8ce9453107d0ea64d7829d13560e9414f89b305ea086419e815b0f7a4b4496787cd09ee0ea44e296fb0b3a26f449f8383071a28ac0a089b1135a039c64980d91372200c5e593a7115a13849eb89ba87534b3c27b87cd0456056c14f89b3067a086417a83910f620e1449f83b91362462443483a9033e26f440288b127ae324c4dd8139227a5d1c060868529951ef64d7815b053e26cc19e8219137e1ef482e886d10ce422c7ff91fd228a24fa8fec29d13560bd408f89b9233a47f4132836729453ffe4df89af053e26cc19e92a71ffe26d2953c29f1366271482e886d11920864c3794389fff0a7c4d982f5138a0e4449f89bf135e0cf42888ffe9a4f1ed4693976ea3030994a98510ba7f210625fac38317e943a61c8895a952f1d2c3d3450984422a8a1d8c3b10a122a5a82cc6952d3d3ffe9c685612492032ca364e85841e3ffa740c223021a01cc03a95489537259c1c88a9a9c5f05240a580189a4b016cb834cb183fe5bac0cf97d892e3088c0658114876f4b340658c7a87670e3c1c689708763146c58a42f5853e26cc1d889c305ea0d2477a43b185ea0ecc14f89b3053a61ac1d889b5076e26fc77a95532f020cf4c0593f9135e5064b7b43b7853e41844d943b1853e26cc10c82f530d65254b9e89bf221626eca118577251e26b44db89c530ba48ea17ac33707660a7c4d982190762219c845885730ce0edc4e1835b30da1edc17a89b52aa65e046588f4b13761c3c27194472d860ab44d89059137a34944df92d10456602c2c690a50795349614f89b304320ec443688c918ad0bd614f8337076e0d7416d835b0616270cb5c89b304320ec4433908b30ce21a445883b3053a26ac07e83f9289e0bd469290d1081e4e9c74089b9255244547178831099e5cea692c41907a6508495342f587f20cdc1db89c330da0a7c4d982190762219c8459867076603f420e82f51a490ede1db89b530de1ccc7a54c198f7a315a1dbc29f13660cdc10c83b110ce422cc3383b301fa0fe4a4a83b721a230643998d259a4a3d6474294791c653066a4a84d58a2226fa1dbc9b304320ec44348419083e0f4c27b8525221613544dd43b387660edc4e143b3983201ac14f89b3069261b43db83b328ca607c43389bb135e422cc33940c876f0a7c4d9821918321f1c77a8343067a26b44d7985d0dbe2f6c35d89c50e7219743d883b698330cdc035829f13665ae48748c19136a079cc379181303e05744d793d3137652644df56b9853e26cc19b82190762219c845986713860d6c1ae87b728ca4a9e4dd82f9288d306614f89b3066e08641d888672116619c086811300d61f1c87480eb136a5e0cc3796bb2d724604c0f8159135e0cd41d5834f17b6610460c50e9853e26cc19b82190762219c845986710d22014089806b053a52540398075254e1494874834f19fd4a9e4df89bb017e4a9a874c9bf066e26cc4d78511303d0ece3db83b292df29c44b788cb155139c6bfc835a85eb0a749fc829f06b60d74bf8985905ea0594a0c83f70bc6417a17ac29f06ba0bd414e93f906b65fc473892bf18c20fdc00690e8b0b30a7c1ad829d27f21a5c1f1922b30b250640b0803b2bb20062c2cd673053e0d6c1d5835d1ce2505c3ca8c6130b25d9432686030d0533fe1d58cfeb0ef2a2c8308a66b0eb28dc524943512b561ce65d9871991e17fc3b68682b0cf0a74c3389aab0db13dc28e986cb0df13dc28d986da59e26fac35c4f7259e61a664c8703017d619e12393f9222a4e9c4dc56c5a7f25b12a27d2cf0456513c4e1829f136613dcc315865804e25a2c31c34916ff26cc4e18b7f137561867958e251af239ec2fb93850c264d6ac2fc9b3067a26bac2ec6930d2a5d7ac2dc24704ba2df604b8b7cb0b31f049d39789209954fe6fb8e571f6a3ec4a9f8f98b0af511c9fc8980b0ab3304be558539506))) (q (ReplayFast.packedGroup 6 0x4e1a740c65b094e0aac03a8113021a043c1ae835b03ce0174b6d831f0c3e082c74081a51b1a11dc23e80a700322ea451984331a7616926c6c5ff1b1a1b6c0fc4d8d8fa65f7232dc4a705460aac03a8113021a043c1ae835b03ce01741e9833700d6363432d96ad16b60bdc00c94472a2a0a5c05490732cf15ab632d8d8d094e0a8c155807502260434087835d06b6104c0f3805d07a601ac104989b066e036414b941b288e6272a97cbd7200d196e6c684a705460aac089810d06ba0d6c0f38337063e082c740807500ba069430f82890522043c20983d300d654bc36d86e3190217bc32d989d07c21d52a97c10f31355456a9c94ee9b1b129c15182ab021a0d7434080d91b1a0a5c3718c4ca8370c6c09697f5041536361ad84a700ba5dba253c41303ce017408f95e900ee00c4a9784a72b9e1f34a8a858d309d129ea97805d023e01dc018911106ba0d6c0f3833705421a6491d989108ee318472984a71b1a0b1ca0d96c29b1b047c150869921b60a5c0fe81f503ae5ab2253c1e700ba047c03b803108fa394c23b82a104fe11248888ed92bd20d7416d835b08260fe414483192c7e0dec2538d8cb12354bc08f82a10d3248ecc4b552fb132047c150869931221aec3e0952f00ba01dc01881e73135624608f82a10d3262541ad552f80ba047c03b803122223b6420981e703be6244a97805d00ee00c40f383d3066e01acc4ed6791666375aa97c35b066e408cb1f90732a5d624602e811f00ee00c488881df05421a64c48589b8b52244cb9e580fa00e603aa97d52f289d1e8e22c87a2b09f613c35b9896b09f613c23b5899823e62646308e5305620a82c4cc4130baa07d40f8811f2bd20d6c35b811f054262643ca8321063a0df46388296b1331f34c394d8d9666436c7208df11a2636348598eaeb12f1ae433a977c894f104c87e83e12046511c36484b1094e5d942a18476894f11f42538974ac4707ecb1158958d7217fc60798732efa1c3489b5893a00e44d2c48c6b9311f303c15d588d8f924fec2e94dbdaa4236f2c45c1a50abd16e601885b8b1131c14c13455b8e9e156ac43c6e12c155aaeb5593f8afb71e74bed513f8bc644fa4e6ca4706822732581cb030a595dc6bb88018930b0064096c12d1309621681184131301354e6a99080b1075d9434a8620b1031f243e186e899471f24651587f8bfe323c3b6867cb0fb095cb8351f18bee47c411b5427af3e10fa926d39f0bda509a2a9c553249961ee7e986cb2e0704c4096970305a5283650689fab0f35e7c22249e586762792c3ad3e5138561c671e8a251ac5602ec058e5698eb163463a586fad3e169254bc7c5152d1d163a28c0eaf3f1944bcf586daafa5a32c35c7310e661c141d591712f3a303c3bb9023193e4cbc19a85e326861d34376586788be3faac31d0332c25195632886550e5912b62a184acb0b3083ca3f44539b16114c7b14b9fae1217dc5cf444f9ee2113c7ce584b99864cbc34f9732b0832f6cbdc582d8dae367c3d8581f8dba2dc2c05d5211ed9269e27f89a6b00b4fac1aa57f18cae194cbce57d98ef21b9abe9c3ab0e0a323a613d5310d011ad635a8c26ae835d04b304a4f805e293abe3c3ab2f8d5e2e7a68da5037237e2bc1d28d1e0d558e1639562889f113c6d34dab9b5606e4703577b81b21dc2bbad6630f4d5dbe34083ab2db654c24f3c9e713f15da62a48476a5671c1495951098bd217942f69108aecf14b4815966713015d1eaf4877e93d3280c4f489fd1f8e252aba0d28d20215cfea18969c9aa300a46a84a4f804e00ac6aa482f951a293c4178a8aa6c32f5cb159360ae7b2a3c533915f15155c8e6fb8da303723d2ab57d6af08f92a86537938d1541508ea11847c93e7163486649e193c20cf44f9570b8bee4bfa692c0771a4a17ba3d8c7bf0f61459e3469166adf71cc4c0e56b98bce19f2b51cf7d1a26398ab3ec9c5138626bca57893eace759f418455fdac0611d2aaacf6d1a26395aaa4cc5509293aa67998d830fee3aa24b4c08912d154c62ff8773191e19faa8fc02512d143e612b85ee9db3004487c4de388225fe26e7cde305de0b8c6e74de39db20b9c6f155018f8e0eac382987117b52e0e0098b8283f319e40fc40b785de02da5d0c50517414fb62b493eca9770e4cbb454a38f5e5cfa9eac21b27a952863a395549e07116c78144fd843213f2519ca332b651ef63c687bc9a9f19b46a74185868e0612a4cc11f2f1552462fd964c81d303a4ba053fb807a4fea2d5c6cb0b55520e3e196faa8f31ed4bb7546d86a25d9aa32c4672e15517e369982c89d7019427554538a86117c2f28445002e179c2584b7d848e2df292ac11f0541427e01192549e07190484f420587460812481c19f1e050bc61c582f089fb13f448143b58a2e0ed241ec70f1079129e30f91351466129cbb2544f951608845334ca78c26329aa1ad3a30c6126a62c189a895372a6c534509381f6082a783c4492ef5375e8498fb492bb257477c4dd39bae374c25c8f06a8475c8c23b4dd7896e13146eb53d3b00a11da42ec85d14114e9e9f59826a5a33f8419852cf9f3636942278f6ea55317a4953c01304bd28ce2098a3295ab2b544e94bf59e463c1422b8f1e931313dca8f49858262082a4c1c9831309217642e8a0e930f252c501839113dd260e4c18986928f26244a348cbafa6) (q (ReplayFast.packedGroup 6 0xe1458f4135826a196c08f82a11a4a0d6c1ae82f9121220c409a865b023e0a84692835b06ba0be44848417023e0a849468ed92bd210546308e53230e4fac15887c100ee00c429698850d924c8c25885e52c5625ac22190731d1525aeb9b96ae921304d432d811f054234941ad86990bfe1ae46079895115b1a6433797652f52095c3104831806e31849f580768cb704d41fc82ab01fa043c086811300e601d44b5835b06ba30cc18582db05f2196c456896905465c3ca238d8d082e181448490db14e658dcafc8feb0b1a55d42248831154129ce302896905b601d408797ff1bc62a82484c90904de29ca550d0db15423eca6c6c96b06b60d7417c88ad2e1e511c1518135251a0aac4b4810d021e044c039865b066e01ac27b84152f0614b46c38c4f951a299c4b287bb189d361ebf384769063251c4188f431b0e38c2418cf411d0e3d542688830954303f4550954d2a592a867d28daf1c16399c045951e94e75ea49d349698bfe193c9c394991d0122b6155810d022625ac1ad8135066e29cca1982a3115a0a5c3c7866b09ee2dfa456c13512d60aac0878aa105464a341ad8a732866043408980730cb60d7417c82db186601d407e833706420c7c10581a51b1a4aecb1b95f9082e1e2caba85a706f6112422f894712d222b47a18d8795e6360a4b4ce391d563d6c6f28d87005625a26c6c41517da1d548398a67151e13f45434bed88ee11f4b5e85c92f3d2a86539896b06ba0d6c1558073021a17fc1519499052e5dbc8e88ab094e704d4155810f12d629cc086811300e601d41ad835d0cb60a8c9468aa11ce249b419b8b7e95430be420a972b06420c7c10581a515421d54839973c954311dc23e96bd014e5e7c3ba981094e725ac1ae835b055601cc08685ff0546526414b83211b1a5dba4b5c2a3026a1ccc20b86050e621cac4b597f1051a5c3c31095aa92d71ccc09a84170c0a0aaca4a810d12d65c7414b87970d42367cbe097a12ebe3cf45f6496b8e661cac3988135082e18141558073048e4264acc896b06aa1414376496d9daa0b9c6ee496b8e620aac087811300e64264123959930821ccc3958135082e18146ed928d292a01d4086833700d61b7c17c834f310e196c71690f312d6005c21b81a92e7d25aea6a877f017e4a8c0c3880510d223145508479088e58ac7a5896d12d6548ca1c8a72954315842a68aa106f2548c539918114d9376e6478dda9eff395425f8db89a4b1ccc3958417006e181403b8d250db21b2cc024d2580ee016c76c91311b3e5e7414b86571a491e8e35d904d2999114e96787a308a53d9633b82aa8c5b18b48f796c29e8b00cc0e881cb199d3cee38180d90f7e565c3d34edd8a4a49b2757c4ff13453aa6292958e9d17296454893bd30a139fe72784551cb938b62f490f32e3937167d58ebf1f3621247744d8f817e3d2a282d87d16e10ea6b3a86ba826b141409a87310752329e150918705552176acd82aa8a0b04d4209805d021a044c03a8ca706aa14140b4902304162ea40d2986c8a0b044c086810f00ba141432dc07504122d6cb744505994e0d5409a949500ea044c086810f0752079c02e8ddf0cb6217414b941b0a092176398872b063e187c89a820b200e0694053979f30de4552282c13500ba377c32d979d021a329c089901706aa525403a810f0752104c0f383371b8a0a5cc4483e304ca005c054826f014a3c1c23b8d8f0a0a528442e4d8f8ede37b2282c559164a14146c797851c023732653c10d023e04d41a78fdd194e0f9cbaf97f12e3a0a8a653c10f060a01740898135069e3f7436c83a903ce1b8416d9495021a1c4c20983f91906377c32d82972fe217bc1f18f07194d37b62d29769264d377e08f82a29b6b01d40868c78875304d41d4811f1b6a0d5438287310bfe5f4c6edc2a3305a5f726e2d889052e02a4a0d90072ea936d609a83a9023e1b8439587310dbe5f7256dc12d21e9141656d8adf0a0a2b1a6aacedd1eea3d944248eae95373d1498d43a980ba444476c81350e26104c0f383d307f20cdc03582ab0d4e1f1c35b8db51fba0d5416d8c0f0dbe37b4257872b30e611246aa8ca70baa5a941068a9b1b8a13fc82183a91bd537166898e41098a12dc6e28dbb3012380a653c0bf1c82344c6f58e8b194e3dfa6aad31b1aaa376c26284b71bbd376e79d8ddb194e39fa6f6c7c721fa60726dac7c7069e54045ed86770d8e06da6c7c0bf1ef935566da84c51c59129e2538d8f037a3552253c1bf037237b209ac135094e0d6c20981e700ba0fe415182ab021e0434089807525761e34b56967908ee3aa414480a9304d3aa60f382ab021e11241ad82a3021a0adc95d878b0f1e1f0c13f80fd052e0c641bd89471d515b0e527823aacf301741ad84a705460aac086811300ea04d420992bb0f1a1e3c0f396ad021e0f4c19b806b2d86609c14b80a9283641cca239678ad8701741ad84a70556043403a813508260adcb1b92bb0f860d74bde81a50b4d5ab695d87c3156153be8668cc09d031dcc3b697c68cb71a8ca774135894e0d6c20981e700ba0a8c155810f021a044c03a865b1d0204d423b96ad052e02a486d8fe12ee15ab63ce9515304e05a464a413585460aac1ae835b026a5f5c06c977b28524c5c14b413585460aac1ad96ad052e1e74a499515304e179c09a81692046244425856ad8bfe) (ReplayFast.packedGroup 6 0x4aec3e185cf083e11b434050b9ab664aa27bdc12d05a9379639198229a5311c406a4ce38f9a461a19cc9b3135e26b419c89b099bb10346944bed8c0a4c8a40fcf8f09a23eaa3f6c25505411356320965289931ae488f4499803251dc2f7427384e60a5a0a1cbed090e13543f686e10dbe26fc4e089c50f72086c2bc8143093226cc15580fd271a13241e083cf2c424d6445480410892338c0bb81411a9a5c2c8688cdc8993538c4da44999bb2460c4d7893f02b64f0c94d966a82871b7c4e2857913821ee438982db103e26cc9c6985f1bca0fe410d89c52872231445588b10af227043dc841f078222a42648139028605dc0b7849919ba353481193531376184430784d8903f086c36f89c52872231445885791bb2460c3e589af127e1cdc682815b02821bc44dd88a9291613623f6c4d50fda13542438bed137e27044e185ad0f72207c4da862b18ae3cac6a688c127b659ac8868d0d053226c44e289ab056a1a3496989ba903f26fc24389c10f7216b45f68f7b27b644344d883a12172343414c89c513560ad43a0868d13761bd440f88b128420f4c20e50b9890e13544df89c1124a4ae446288b11182224420e83d32842311c4dd83e113713dee26a8f1c9c730f844dd4ced9a3a3cac7848cb7881626d2243cbed05b64b3c24387130f8e391c86c8bdb19da32dcc2f4ced823e1a9c68e966b07f2379471c4cb7823e2fb424386e11932568431c87030f8e391c86c8bdb0dbe4b3c65b86a70536460c4df8925138a26ac49f8fc7254605043d780df2db20b348a2928105fa0bfc7bd8ced19ba5b8c67c4fc7937e24fc4e28fc71361121e96784870fdb35fc78e4487823e0a6c243966b137e2494a1f89c313564fa406f90b8890f37941fc87cf17da2ce414d92cf023e1a9c16d89bf124a50fc4e189ab127e16b43da83a501be107c20e848707a64fe4ae9986127b6443415a89b1137606440ae87ed2841121e08f89250d761074826868707a6121c4dc52cfb0d2526a67ed13519fa5c726f4c9bf1bd227022a9c55304154b26bd48332a55350341f792c90c360cca94bcc4d28fa0a5a908d43f243947be35191eea23f107c20e86010c3e3f749fc911f19ce44d40cc9006a3df03e414b5199a81a080c84e870d0665460614490cf0542443413b92a904e9447e20e83e71fba5dcc81550fd852e0a8287ac09f2555433e1449198a1071e9c6608710a0a70034af65043a5360a8280bc2a1055603b414b4fa5a51a0a927bdc64f0f960efcbe996ef18b53dd62fa85f91e5d3d6e857931e9eab1c8c7a0d47b192e049c09294cb24bd3aae01c80810e463aaa79ec22505553c4e09682d89d5704440858bc29d174a5c8418c4697db2fb4c3a8f1d17da526a743c29b27f139ee07094fc9ce35b5c1554b4982162d22733c5ff17021baa6f2d0d1083d349662380e1223d27961a389e497db2fb41fc87131c8e436491884d51a4a3cac68e8e252582469c4118f130fb65c2473d8fdd1bb25efc6f289b29c733cac68e8e251c1718d48f795469c0309c41504dff852e0a926f6c09d1bd70a34a624de9927e56f44dc4de5937e26b443889c49bc7367c1524ddf98aa5cca5f6cddf135a26fc6f18ac31bb22fb26f1c9b50a363c726c6cd8d13a5377e95898751e39376e3818c988e470e9c3914daf8d1a5472586c7cb1619363619d89dc9a4b2b0c3e58bdb189f26b45f6c33b135d2c7e0769138963704c41bf4b0d8f8e0aaa57cc12d05ad2b9694d88f701a92b0e9f389ac94e70b5482996a094cb3624782496f98aa123a480cb6d0269219e1bd837d04de4842432d5f1055520be9e98b8c870b2b0c1c28ae4826b04d4391c3ad0543377c15045058e0a14122a0ce010a82130c6f445419c025bb4bac42b19bd637fc25d8e0685475e1479b41ad897a3dd209ac13525d604d403f8113021a03ac9f78337105e0d6c1ae8c3305f20ac436d80d9035a0a8c387816924da13c4a23820b0e465d12151c07f023e0a8c0868a73237626d2158c07f023e044c086810f01d62ac45ee854105621c3c0b4926d09e2511c10597450d921c8e2a884b085630b6c27d932f1bae46ecc29931b14ca44f49db82b703420ac22a0c07f023e2ac41518113021a043c075806b09ee14cc297870f02d2511c105829110ce5d142a0847d1226077c62745418842062c29984f700fe047c9f785610b92152c3d387392cc6433cc29896f28e61c8c48088650a8226f2433c16904161c3c27b928d1302219c3648553096217240d08913189d29ce06c96c13096327ca14957e835b14cc29787c32906459438781690f4e082c3a681ac90cf11f423b854b17d920be09a807f023e0a8c086810f01d64fbc39987312d6e20bc1aa923910ce29ccbce8c0f15f2178c2f482570dda0a5c3a6827a95f301741fa93b302d261ac80348678e661cc457c872b251a49b48dd8b551be2219c36b86dd0a0b367c2824867866e58c47bd973710cd2be62ff97d3305a36ca417c13500fe1cccb5b87310e56047c1518113021a043c9f7833700d60d3c37083050dbe1b646ed8d9f2f3a2be47ee82972fe209ec89e8ded105d2be694691bb15424c9c0ef8866954311f423b8549255529cea9c9484905f11f4489882f14e9219e14e886692d717b4b5c4909a9de0fd2418c4071cb5196e57b838916190ac6158938d0ac615e458d42b195f2)))) (q (q (ReplayFast.packedGroup 6 0x1c3c2a98980a0b3073cad35031a06219921b9c0a52549081e32b8373040e316a2afc74f0abd3fbe3e782a09f8f51ac5044c4f97ae4b1486d4b2b93325b345954b7f96aa157a050c0a11fdd27ce00893ce930f304492f414382862dfc4f98c4f130e1f34336982b2d1658a24c3c14321821f345bf89f3189e261c2ff86832fa6617a781c703281527ce5bf8c4f0cea050c3e686771e060eac19796f70d9607ccbb29117036e174cb838cc12dba27ca781c14321823f1a548ca6712ca2a44a5c8a8e8d9b00443664b7f930e2dfc6bf4bbd89c2420a4c3d55b177a261c9d38c4e977b313c4c3844902861f3408f80d5249642ac0ea8ef5136a430406a91650a4e2ef268bc43b30292ef68a6967320b9261eaad89871e052dfe8608142930f26dcaad8c4f02861f3490f867708e2173447884f7130e149cc2949878286313c23888f10cee487caad86a716fe261c5de4b7f82861f3462784710b9a13dc478852116fd313e0a18ce315cb430415049ed8b32489a457cfaf097e37f2178cda1097e355a102c9af138a26c44de88af137505961d38db28287050c1028ae5065e5bdc382816126861b2c34981b7040a2b943e381432dee07cc1df816503f650341d582f1075227b46698ad495cb0bc40a18c4e85e3050c10282f10d4e1c1419787c72dee05849a1869303e60efc68b46938d262f2a178c20505e2447c10290fd05e30bc40a182050d4e345c22487c716722b942d48a649a2f0a8482e827f1de6345c77e840b25510bc610282f120b2447e391982aa0b3081487e82f08d271a4c82c42f182860bc43538bbd20bb26b482e89b285e308141d382f1305643f63e386d70dba44b2178c9ad074e36cc10287c7077e07c459c829b21fa1e5c34b911f06fe26bc4d889c505e224fa88fd48f223d43f6af882048287050c102832f0f8e1c1417f86df2dee07cc163985d03f6080c96783bf03ae4c3487e5319b0ba1aea1f5c3e307d614aa0a1c1431f8d4086802896f01ee0fd27e3d85f1f8d2bc65788b049f8f1a9caad93188eb30dcc3ac4e75ac561682468d02111a2041a5decefd1de6345c2058e74828708148c181430536047c36f985d0f8e2ef439489af138a3f1c49f8925137e26ac1d1815b20aa037ca5b89bca7d76174af853d382ce4f4a9f3cf331e8611347a851b383aa46ca9e9c0f729f53fb67f69374a61b4c34bfb8bbe926f24c41108936a76314cc1dc448781461112102c2050a66121a818d03107894e2e101983692af255c1a08944840b081420f852d281a44ba941c0a304150816941820527164e9e2248c0514ca1934b45538ba5060fe4781c6a71e054a0e941938aa71b57fc3b69788a7170fe43539319854209fc7908f051cf2346c2fa93f4a5533bf477985f525514a0e10280ad0d721adc08f83bf167207d406a867708d240144df8925137224fc94189c49e073c847828e792d0635da68ed293195a54a2594c7b518d92ab658283491651140e26e8502845f11dc55693d306fd081678184191ca608141fc8bbd023e1a9c65382a10f1e1f04117829703fa07d48cc837f11e634745158fc72b46075a117cf030542106420f8205051608bca768bbd1e0e4c64589944ea6335ec423e422f8f262ef408f93b1045e3c1c98c8b13271942c69c590b0a71b5224117944f2633107c23b90db268a58ac1b895ad04153c0e630820507f20a6c3e783bf209a07cc1998f02a59f2ef47e34f03977a047c353911f138626fc492912f13721ed46368f231e0a35dc7818ea2a23f59847838477136d39d677e8d171de639d40119680840b081420c87cf05421e3c3c6911f11e63ffca0691992dba0ccc14b90db02ca603c5df52a99dfa345c9fa8e74a23f08143e78bbd041908161dc82050a5927b635d841901c659d2102d40d225e0812280c9b320c226fa102d40d177a047c1028ca6841b26cc11089be840b02b408f829b077e2ce410681f101aa394c35d904d1882523c1bf8fc71356270c4df8925137224fc4d889af217a164c06f91c70a0227b41b082049a3b345c7798eff1ae23c0c74f4d19877e0a82676cf051947344c7114bbd89ee0ee24f2c5fb177a08ea4e6c9e51399276e03391c0868b27bc4e98345140110964ed842489934c6411b43b9828613241dc96b72e490ee626483b91a32050c8539725054203b4676822b26260452264c3b91a32050c26495870cde193c32687cd0e6e1c0c86c8ca3214e0a849679607200e33f4c2f92f128c2301453a44c98286047c9d383b982860ee4a4a97251a32107c300814307721f2439b95a10c9e175411684c905410ee668c8143214e0a846bf841d07a626cc4e187b704320ee443488b1284226ec68e82ab223e393268ec1431a32429c20e83e7083e1804150872309921a64ae786730c9e451a68ccd190286347495482a10556393499496369a3f3f7412b8169305e3f8268ec11f0f9a17541168ca69a3334640a192a905565adc676c41f255252046bf8cec9a33050c20f811f2cd64aa49c68ca31932617c3818d1f1a32347420384ff14f14e3608f841f27194ef64e089c50cc226da9d3d0a7271b59ac6bf94811a394c9e22a8f16a5a7346c0bc8dd4a59f5adcb528d292c0d4aa68538142a54718445a644c98e46050c35b85d509925b423acc6570eb114565be85149c9b08ac726514583aa035288fc22b023e) (q (ReplayFast.packedGroup 6 0x1a8c2894bbdaee217fc6cf96030bde5e5c3d390070e1e33f2497cbbd2bd22a1415583bb16521de447882a50e4617fc03584f708264e9c9469531189a40e41918321192a24ba0cbcb290ef22a1415588f1054a1c8c2ff876d0ee62ef467083f905b6489c36d82f91b3e1e9c0cb841700ba330484180772c065e5c273803108a6526c6aa419796521db43b987230bfe2a1415286db1b3e1e9c5de922716ee0be418295e905561de447884132ede14b4946867f189a4a5c81c84dd201e51ecb028196977b2ca43b9876d0ef22a1420f85ff08321c8c15582a511e22ef41ac93670dd614b42f68f67288d2ef63b68773198217fc36d834d0bde367c5de4b2995622a1635b86b90e4617fc542866d0cee1de43b6938d1506582c20c979312012a1639186b9304524ee3918a829273066c0ed492f95162a1449a8b29151d2486490892f127652bc49c4bbd8c962ef464757718e1a310a9d3c3bd2ede17fc1ac86e70ce23a041468291274d5dbe2ff8ab10eda19c436d85ef0a5a1c2c6215769a55e563abacd69f2b42310abaac40f09215276382949c9b7712dc6dd47638f561d8a7d4cdf71eda12fc7d44513a046144a57ec4ff15f95d3e5ee93230abd1d3e3d386210e9d25de4bb8a46ad5f054c97196aeae933ba47a682e31cb15cfe3dc8ba0ac67095c1974137852e04dc878535b88324fe40a1533da0a217dc9ad4abd8bee2af43194427884e58cc3978729191d46d67c78d411cb2469c7db4ce78756339a808d1b516cd2b860ff8ae09ebf0d1c7af4b4fa67a2d3a68ed0111a39150627b8540ae5b047c33f536d8d4261f2959c34f256513f61a484fc9e071f247814a97874e2a5a139c0f104e50a563298294a5bb029c96e4d8d9b1a4db2b95c22330653da62248f688a9b17a42a64ce78f82339ab8cc2232e313d1e28d8f46a0eb00e483a4ae183e22b82b86c09f2e9d001617180049a4f143c693570ba3e607740ce8c70ae0b37ac103570391e63c72b77c6a32ddb547c1f29522a42326fc90889b8add33dbc6898e58a55f07ec10192aea66b009c99a4a2d944e088451656d987262712b68c38713615b36c1c8f32ad8748640ee56c1ad8211d27fcc00f1ff13f2e4f98fcaad83436c0549661258a562400c83e525192c6e16a8b1b05a52b06560978aad73076c0cd81a109655abe09284f48ddf04a437756ada05614b2377c6ef1d620b424b2c22704110ed6533896529ae0ed4547549da7160cc20cbc9af138224fc4e189b7136226f44dc86f70b0a065a4f1ca1b0682278a8eec64f293a4772b41c0b5136d59e65b480d524120b62103c2070f4d54bea9791eeaceb05ec0bf8cf686df0dbc1ab5139801e4a1a7bdc64f23ba44e47bd949c82630b54169813121bd4a0e4af8a36852b0a5489c4ae9a3f24a0c574567380722da40a956439486457c51b56299fa23c64bf581dc9dcb047408d8ee4ac0f565429647a18f1a1e82af6c417083e017488855ddaf660dfa4bbc34912ed574e09682d09427145c27f8a12ab7b149cb52509da13a44d414b55a7880a3e3aaccc3e30d3e123aabfc19d015530d680284910d3e0fd207bd00727f203da26cc50b0dea057461a84d895932b24012802b1ac52b266dc80271aad2b06a76970492f72b044bd8ac8aa5b34f472a8f8b234e3eb2a94c579115150260089408aa4703cc24a520d8a364832a8fc01901e65f3a367c61b0d9d547630b932eaa0307d43354b4f969e5772a7ecca92f8953ee3e1916895bf038c56f4127824e077aa77cde71bf6102c67b53a7a74e0d62a76c1bd037e355a6e5c4950d365c324b6c96d05de0b8c6e545bf844a0822100c2010b7d538e0a5983495c72b8c54154b98f661ac2390c7b50e4152de2e49774a943624c20c548b9d020d6a093c153024e0772678c023005a33c2a42d40b20a52c963a286ea932b265459240f78922123c07b9570a127018c18f9092a8f707f40fa81d6a8ef028c6224e3b990e054c7f0812906691c9631586af1c761c92a35d4e328d6101c2068d2aa8d73dc42048d42a8730c6c18e8d672dd6082a98dc3d32e5a23d2172c2e51b7148767a78d231c62469c79f40f381e65d2270cc21f243937060968c5a8aff15fcc0b42a38a820a8a6aad31b1c32344c6aa4cd7837237020abc15719ad12be25584af304250924e5c68d0d16272aa19c7a109e1506e1d5828f063e502aa08c52306b9502e0e881cb04154e9e2968e5fa88e397c4c052af81561a127bbcf9d081634e27b3cfdd21365f1a5dac61317693ac636992929acf082c1ba8af89aa73f8419a4aff8e96359a359c6b32de52b8e3cb8d5295bf149c29183f095bb4abc50f48499dbe3ac47bb88491ecd25364a685870b0a283a4a6c9590b06253232dce351a263ce21c2cae315ba158c56f4381870a196c1c7838115fd2b363c693a6870b0e1456646d1995a1b541bd83790da25042592d817164939460d08558992b32542294b47968e39429e7d05304b54e9e3ca879d15052b8e2bb856b15c5397e36a8cad2005394612e97c928be2df270ec3a52c85386672f8e191ca2212470e4831906238f2967c863073504d61a98134a55300a46b147a18f2a1e743d08a82a3f319348fc52a5ae060b5292fd28d1fba47ba913c34d1201125e8f78fdd092d4496892931e992b19348568c952e2d44b666085eea0bb3f7420b455382d2) (ReplayFast.packedGroup 6 0xd74a15835a95f74ac457d58179ffe6056599852d1e390f2e1e595b3028560460378928899317ec264580f8e9a1deaad5c79f0c0e56aaa98c4e130a90eb687882a484eb09ec13a85e90ca60eb45b842f585ea3c623d2c79d0f4a54c4a9a5337804e4cdc9a853e58e664d9a269c21b27ca134ac02c3bb04155ffe0df893e9ef73dec53891dcafef0e9c2e38b64afeb4444009805700b631c414b878f16715fae0a58044aeeb07f40cf9774a87350e49524e3f83be356449f4dbb9c7e13146dd4e3f9c7e12e46db5403806a558277bcef71df612ec77947b7a8061edaa78cbb929e1456e0c9915a812f091c04b981eafcf1a64a494bc383aa2f0abeed3b328d55f6e08f807eaa03108c8ba5173918e07b48b953d582b60cec9ea49098f922f6c1d59495092645a4b098549193e5b744845279860604d23dbc52107c240d4a8084948d670d24359421d842e01bc28f87b7069249e410e49678abe169a4b0c8f10b9a258429084fd12cd500e1f0878f0f3a1484a014aa98f6a1ebc55457cf8c9a5b22be3c5c704520e9cbe38c78adeb0c14b7a97c98b8e054abe2d1690a655bd614c8149025604a4c2b83590e665bd2bd8d7b10b3a5f1408597c79fa20542be2d4b52f631674478973ea287270c8a189beae7f0d4c1a6933f823e286e50c97ba8b3b0c142ce4a19954e28643d98a1aa287147410d9143030516762ce96f5214e4cfab7fc1d516915bd62e392e320460d64b508152a67f04e419b811f267d16762e392e302a2319c14c873306b2615c296859d0dd13d060ea8f40a96b171c11483a718f14cfe99f89ba8b8f171c14c8139066e047c4e089ab136a1a34a5a89bf0a36086cb7f851902b6270c1a889aea96b429c2e38299066e047c4e089ab0d1a1ccc4da89c3023e270427b94b48b8f5bd41de803300720104007800d02720cdc20f811f13820a644d5868d04520e9c08a90a501b6171c2f185e907ce33044dd933f2f6223c4550965d2a554cfe4e0973f137d171e4dc89c107a65dac4df87b9267e171abd8c11f2f6219fab7ac03300821062b6ac351120127564f8834313a9550e320826ca4a7503416c51eb8052494c8f54d51949e35420c0c21b0302201446285c32dea1ee450f4b05843608645824bc583c62de45e2954318052bce7cc8e571b462bcc7da54678e06519a55bc33d06862ada7eccf731ec611447b74f2988ae5b52793c77129f53c2e7ec8f0b1e4e12dc7944b25a9a22c9284ad0951f69590e7f18102a55f01fc1dc5125975258fa857d0af224948be1449181245d3a3e27196429a6f5f1c1ad4c898b3e077a3bbc05701f51d3e276874f1911185630a8e8f1f2910262048d368d6b1e8435a84ed255e058c3bb4d3787f634dabe0c32104b928064fe8a0113bb2774485c7b512154a661139298af7b0d4c29957bb935e270c48589bea2bf26cc4e1915f137d5ed62718530af6714cc6a650e780e2439c59b4aa78f6a2a9abd8c11f23a239b4ab9976aaf43032c7a053c784f209d432b93c6a6e71a34a5a528f8cae09e26f0d76b083136ae11181dd0292052c5434d85afb60cd26accd851ab236aa6c2cde11b0a06ec7ab4aa78f722a9a3c3c78726e5292651b8a49251e290abc5ce9b1a8a554472e5789a92a6232bc2c52d07d214cabc1c0cb2e015deeab993872bb95c061119700aeab5d546d3576b87e614841fb57559cb65d547dd4e118c2e3842b21c06502d53ce62028d9298d33f1479c8dac98c7588c6348c62a507290c51b8a3b2ed62922634d623177129c618d8c6904152956b218a468a131424538495f92be295494154f195f20cd29e8c52d29e214ca73ac4df19051d665e387590f4d1f6602787d88c2b184430a8e9c99df184c1294a8fa7a218ca544d2851ce92a1e961940a94b32a1c52c8a8f151233bc5454dd38b4a10dc2d44bad9ba62eb2bbad7e3052d5dbe2fd91972a795bae6be82e91ae955beb5886ec9e733ce47324fa399820fd279ccaf31f453b7eab78e3c9b8b3ba478f82dd1b8921267858f391dbe0b744244555814e1554b75571f81b25c7abaacaf31f395c7e36d971eae53465c11a571f8ede1dd484156d18eda1dcc84154dd8ede1e9aa57c067003151ce4d696d1127d518e7c98d451cba3ad47dd53a7a7425d52895c6052c21256e9418a4312b644ac51b44f989f226f22aac55508891e7e2f1879ea57f0a44bda4c69814a0dc46348af8a48b1e8427a4a638766298a54cd1dd270d294e52991b91531471692297288eab152c3aa4a5594aa0e1c4b04e05993e0a5c8f794dc9afb35f470251a98f2a1e2cc3f5059a3aa2ec23a9d2c521b609ec3a98556a0ab045407682a0a01f5b6c94b4e1d938651cc4da4cfd8c02313264aca85127d0b964b68e1b05ca38c25decf4d1bf20bbc72c4b29900a22c48d49463284124f610c821712792a164e28581137d2906b6c893e947b415418e962a946b17a412b92bf04f65c7a4b7c2171c3924bec24944e8e0f36a46fe81b91ea112be936870682af12bc0ab473187c225ba384ca3d1476288c52091c51469144e06a803920b1065e39197dc82cb065c2ff87330e621cac0b2876d0dae105c3918c8f225905960cb87330bfe107c67081350dda58c4363896b2f764954670813502c9065e54282a50e4617fc594876d0ee6065c1ac9771125e105c5de85ed181e1c2436586c91ece))) (q (ReplayFast.packedGroup 6 0x43c14c827f21324b5c08680fd076a1a0422482cb0a0a5b0cbb084652afd14165318947248660c21dac0fd0ef260fc53282cb056a535c33886791d0105660ac83b508771de4a7d43b582b2069408f8ab0856f047c20a95f9049743bcb1b4159a5ae0604089810d00ea056420a82b70769056608781812912056423e89b682b343040d292d70302043c089810d00e601d408f83b50412092c2cd813928162c8c5338a8d02b245821dac93f303605046ea42cb9ae23a7c3fb8ef2856b490c86f41a9834a043c039811321324b5c0c0810d00ea096c130925f053218740d4905d056a14841659489087645943e194fb23a22ddc2b0874d076910ee13092d7087617245bb854d04165a745c4979525422a84548443bb07e11f454842cb823e3c9cab942b580e609842f592d7023e0ad41659572856b06a4087807304b60434716925f034a4b5c0c0811300ea52244db847d08ee1584c01820b02b20ad409c9142856b044c087807304b6497c0868e2d030206940d49489136e417496b807508ee600c105852d0d0a11f46428dd30ede1dd45bb41a9835201cc96b82610bd6047c15a82cb83f22aea15ac07500e60434089810f03024b5c0d2825b2252098420a82cb0bd60ad456d949b08733be47968ea51c4a35e49818ed0856b043c0d4807500e6043496b81a504b6098420a85e31c5a3f7484c878b0d6a0ad21d9cf23264e35da0d4c07500e60434089810f03024b5c0d2825b2252098420a82cb0bd6178c14c8e2d1fba426408f87d316ee0ecc00c81a90d6a5a721d9cb5b025a4a84a4d830912b90b2e2f5829904fe047c15b866b2bf21e2cab98adb10ce0b2c00c8b5b061228ac6b88e9f1c3e3bfca8290b28597325c184913e856b060420a95f904e72ccc78e424b8a420ada0d2c1a50db20ad20d2c075261e0ad408f80730226043c0c0909900ea59dc125929b05425c3c13992d7021a0eccc0d8309025a00646e984390e0a0b1c5ca81a5014e1b54c42843b196a0b2a21dc78b21b261fcc0384f7295652244c18ef6887304b456d82d90f160dd4682969c87670ad494d811f2e1e0a840878113021a01cc03a96c304124b5c5ad9219174a02ac37084392206538c292905c856b01cc089810f213201d4b3b824b253609cc96b810f0226043403a8c79190a298c5244273a5ae1efc9c8984109ee1d343b786df307e256a125c10f00e6044c84c92d70302043403a811f05b64a6c8218289203a092c63c8c8504e61efc2829391308204c420a872930fe1d343b79505291211f4a6b42738302043c64283b31de9092e03a8073021a044c087818121320b6c94d92d70bd617b42f382612c7a092c0a98c85076651046e84181866e09cc94d8273030261d44d8910d225d0606139829913860ad419b8d0d03010ad627b90a705690606035807500e60434089810f04e624444ac8337023e43041df9875225e24fc4df878d087608242bc8333027205640c04959874e0cdc08f89592432082c86096c30412056450e8561027206023d4c7a90b2223c2488c9c304e60cdc0c88d0d1222278c89189be93c70e2c4e242b5866e13dc599851d056a278a488cf8704e510f6add80192a3e10d49c58bcc887701d41398073021e460421e85be84e709cc6bf4437af2a10dc2929430859702fc71f4273866e044c086807300ea617c139824b003109ce13982a100e61c8c08990990876617c08f970f021a0b2c0d38b9506f110ee19b85050dbe1092165c01704e60a84391811300e6617c12b82cb15865d7c21d83f7146605a4488957c859701d4039967730be3b7405f8d810a0109ce150872300ea01cc19b8113021a617c125832f311250342828a9b04e60b2c5614a9b854201d40399677021e047c1fc841303ce545480b982f17de02a49a1938105b602fc6428947153509ce150807500e6044c086985f31124db413986e1158509ce2f78d9f04e5141638296b10dae1b742098504ac67374cb4885a8a93b1e5cc1290d8887b044c086872316b60bfc19b810f00e601d421e82a130be10e46bf443d866e044c94d8299077e43ac3c6912f17ba527a21cc01905fe1b84b3b86df293a1b64b19814f0bde60fc21c843d0b41613e3bc931cb0730a848d690eb2ae560de003804704d609fc12f5835af2a0282386c7010e1a0d62be0c7950f1a2df4be05391a1b2391cc2040bda29e20a43fa882110fa009c31f808b085e466c05e8535272132c63bc968b156a2afc32485450575259e2fd802705d21fcc412823a8a8b17fc83f8cb483ef1de4a4089670f9a19ac0fb90ab023e169c95785ff0e5615124b3c7cd215619ac0f88abf156a17fcb0189668a8b1b242a28cb0afbb5f748dd46cd8d9a0f42566cacd09d941fe325907eb0670bbc7a5582f802e003c13790f0b05b18149ac54cf88b6533ac15c1b9127d135e59b8bb116ea135c97746e78bfe462ca49979d0dcd608630084610cfd607e3008ac49f97016c5a94b6f8bee4b042028b6e83cb17dc5b781e496932d247e5581786a20a82b1cc34f0491475613f82a0a1df11ac3404837821a43ba3f9c089106e1fcc4729301017a0e2cb2651858be618c48ea903696171e9c65a918483c348cc37581e10d922c2a3c0c4f72c722cca079c0f30f0132161118c84add70d74c0b4d61add6358283ec10522ba24f26e2cdc51e99372e6e5907cb03b) (q (ReplayFast.packedGroup 6 0x2914521893f0d1a43fca768f4e8173056402a8901082a429c0f383bd021e0a641d38113021a01cc03a811f01fa0fe43ce909906fe0e7c1a8926d304e2ccc0418f951d3a36b401380b90fde1f5c9ba847f16490e7e1bf811302b2015448083a7021a61ec6188dcf13590dfe0ac805512021054853810f21a20a6407e82db06a60dfca4d8f591f8a31a4aa68dad229e598401388250fe63b221bfc60129310b2eb7a981a856f5fccc1a924321625a5a0acc0551202105485381e7077a0a641d3811f02b20adc3a286c92c3a02fa15bc1590c0a01544808415214e043c0f38299021a01cc03a82b72cc202fca4d926d2b1e1c0c342843707a10ade302807507a201540f381591202105485390d1082a02fca4d958f0e0613b4a18813503f651bca604159825a17dc02a8901082a043c14c81592cc226dc23c80fd1b463d2c7cc808b0b3a02dc6fb4159821e434420a80fd279104b6302810f00aa24040f38415077a0a641d38113021a01d408f81a5109653a43a2812d02b238fc18297c682b3047c08780551202069420a90a703ce01d405f9769293504b69c38a9905f23dea02ac181025a0154055c1e71e21015602a8ce10302043c08f8d771e42388c7828159015509be7698e291e1a3bf41718d1283c7009c59f41598bfe3624c278c04815702ac0c080fd07f2009ca9281592a423b320acc159025a015467080ab0302043c089810d00e601d41fc81e3055a4e94689887505c61f6c39197090e2609ba156cf0908263c020f1c0550156060408f84f7055a078c750864f0bfe4e1c8ee82b50eda1dcc509828d15050ab60ac861300aa33840558181021e044c086807300ea0fe46898c0b05c61c4c391826f85b6047cbec983f16ca54120acc159030239e2096c0ab03023b3c1e9805519c202ac0c0810f022604340398075023e0fe4096864f0e4609bc15684150c020adc33e82b529363c7215ace470f610ab660282779f9a33b2137c64f0152598486d974100324a342328ba918c906963269820825b060475181811dea0d8405581590226047c0d2837b136101560ac8181021e04b420a81e700aa3c548688f2d1cfa35ec79783f91c5617dc16593510e2620843eb904f099e284a02ac12d03ce05640c0810f00ea0fe46bb825101fa39e47908f110be601548688e230946009c9ff8bb52a7a022caac934c84a311247f5412d8302043c6bb8181015601cc03a83f9025a09420d4c3a3073e292a096c113021a043c09681a901060064045826f16b652245f78e23238a344a137d363187509460c08f048353522407e81a8825b522407e812d035309bc782412d81123a8a055c181021e044c086807300ea03f41fc81a903ce02ac12882ad04ee020c00c812d16f202246014277a9123c146bb826f9eea495a128c1810352079c055810f08ee0ed2055c251035205640878113021a01cc03a811f0e4604b400c8277248602ac13782a121d617fcbbd4277821a044c096801903ce043c08f82770a0a0a64875896b0d02179c21e82d884ef193c0508277200e0a3427585e70ee211d455d8b810a9909461288ce10352079c0ac8181021e044c086807300ea03f41568bc5025a006405382b5232a04b408f81a506fe141487585e7aae625ac2a6d25307ed1416096811f202e5454a068f1305a2179ca4c42b5823e5f3a128c1a903ce05640c0810f022604340398075023e112461f8c05055a09442f3868121d6405c15a80d915f1094608f9064835306040878113021a01cc03a811f03520ab41288c05089233f41d9425183520604087807300ea09446bb8f23021a044c15680fd1e2e022c5a184a39c460bee01393152a790ab69b180a9130909460d4811f04a217fc626425184a210540d4807500e604340898723025a0064054810f023e11d41568525306a1b2c2ff896925e90ab60d481810e4601d4039810d022604b400c80a929d20944156841519c205641fc852d099e388c73c96711e210ab603a8073021a044c09680190152043c20a84750142193c08f91d10b921634290867d306a0ca43ac828d29a109460d4807500e6043408981810e4604b400c80a50152193c08f84170c020adc9c38c4d28de1b5456698352f525ac43c08f1c83530fe4087818102b20ab40d4865d19c20942165c027173d09467118e791e2235dc7908ea30bee009c02a8089046e0944410882305061f5c7f387db209e4884b848bb124ce214ca5c41a98302043c03a81a908923faca4441a982b206040878113021a03f41fc81a91e4639e47888c3f1aee3c8475185f30c2601540448641059602e499087ef0fae206c82786bd0946133c6418f1a859700a40128f051baa09ce17d82428353060408780fd1c4635dc79095251d4506963c58797077e405a0acd2d7022601cc08f81592e1e0a248c08c370142433c1df91ad064a0cac3c585e927562cb20acc1a5021e01cc089909925ae0604086807501fa06a40ac82cb04e61124282841521a2526c77c8ea51af23cac7968e250112009caa6864130ca2b3c1c495408a0b11f423b854d20562ccc28291352ece105a2a6c12d064a4f3400c44d3948e290c2698a3e8a0b12542098f1c84e7043c0c082cb04e60ed6a4489b684e706040ac81a9034a09ca165c159035206940c0807300ea0fe41658273882a079c93682728597047c089983904ae) (ReplayFast.packedGroup 6 0x26142ff938713064d9c54c4985930a17fc9c389830ee61db462691d12616193caff87a715065e5c30d83b92e7614ba4c2c5ff270e1dcc937828d0541260e36f85ff0f7e193c3b69759153209e400b8fd3302e25a668682a092bb1f0c290979892b7275436f8b1292b31db4bac482f8f7e5d62352c2e91a25192632486a4863f08a41d3805516e63384aea93ef21a2179441741998c020662052c72322760a2462490cf0542029418f9804925f00840158cf6922337dcc198e5690cf103469c485390a6396c2fa8e3c90a717dc2fe8f70900f1a7cb99959900fd0ea63e683a88fef1f3435d977f0ba51f4e2ff867c8f7700c408795e48f27102c2fa87928aeb1154045953d100e18fc22a93370aea5dba3c9d0a10ee3001c84f475985b60d723a1c04f004208dc48c91a716de085c41087b30e8657423a7c10f00fd1bbe0b2807e8d6b00c4af145eb82ca39c22f3c04f269e4bba2cecceb1e72369a2b8c4551f3915b6309933c8aa701e45ab805700b25bf22a6d67b1cd11416560893e89d714c4269d02b2ee65032257c1df127d128e18293cb02a2459460b447f993e47bcabc8e0488731a1492243ada18214b2196d2052a6a2dc2157c78d0f2a1e7458542ad855e3442137d32502c907fe87d81d18066074403f80770e462e0c0ff41d1821e07420ffc03303a201dc02e95e91db2444c03f80b11fa20ab41d681ff05420cb4327827104dd0cb67e883ad03fe0aac8338f1904f64a640cf975d065a58ac1be928525b64d143ca84f5087217fcb60868288733da423d8ea7125d07fe8f981ff04f50eb61d88b392de21e3c1d643b185560a8434c829684df09ec32b81ff055620fc1d841ff8bda1794b6b88f70dc9074605882ad023e074423e8913136d0746058822303ba068402a93ef055a00cc0ff897503a2343434041ff80aa01f402e911b0f1e49bca9c41d181623c6401980552516088c86e9381065a07740d081ff27de0ab44ba958908a63a9c13740b18396074421c80b100aa03ac9f78723174902c60588f448873047c3918f44876317942f6959b0dc90ab6019912b00aa01dc02c8057055a502c9af847e855b00cc895805500ee0164889975d065a015caf4914926ee4b84156906707621ae435b866f0cee1c8cac3982287635bc4abd914b08f2394c630877f1932484c59988f326764d1421c42ad806644ac02a807700ae016476c91490c0a4ddc05882ad08f20aac59c96d711ee089490a878f0dca082ca9185ed2d790ab602a83b084df3c647e8803304de4594113924b25be48dc2e98b5b04164dac3c7819d084e548c4ba426f9e3209bc15680552bd90ec615582a523e65fd2156cf19006601f403f8bcf03424b6c785426f80664dacbae826f01d601f403f8b850a6614ac0a98bcf09ea1b64a38426f89ee17fc8a5803300aa0ab4889939b199e0b6c13784cf0a5a1ca48c186df0db21cbc15097e707610ab602a8f45082a073c8a5939b05b629941fc8cec84df0fe41378ca3055a388473b8d73209e2f4c9c2447f8f2602c221eca9f0ada2a921cbc7ad0f760e5a21bcbbf2fc6075a1dacdbb1c810e7e2cf8b6885970b2c50e857114110b2e2b28b26852b40ec045930683c7067c37783788173123c14a849080eb180420f407386425f0414c835a80ab015448083a70226043403980750172078c913981b2dea0b2a0f1c05512020e9c0898db48173015448080b9077a0e9c2ff839f06a65264c1180b9021e32140f1893e873f047c02a8901074e043c05c8c85127e1b9c0f1c779158106060d992608173060402a873303020154480810f074e044c0868075017214840f18c79190a24fc08f89c1138626b44dd87b330b1078e02a890101720604290810f074e044c086807300ea489c1658c85023e24fc4e089c32a6e26ba05cd33f0302104c05c805512020ef40878299074e044c0868073244e0e7c4db81e320e50e7e02a92270302104c05c8901077a043c14c83a702260434039847703c759842968e5f2132154a0c0c0b900aa24041de810f05320e9c089810d00e601d408f8417214e4fe40c0922706a233fc80e812d1666375c4db84771c220dfc76b84d28303015448090a703c60d4ca4d81808597538cc0d418183c60b2c02a8901074e043c1a980b9082e0f4c8538181060a38fc64285612e3e24fc4df82151552170c46288b111fa294452942cb80aa24041d38113021a01d4165810f190a0adeb91893e83c7043c05c825100aa0d643958113021a043c48090a7025a321449f80b9082e40740f183bd074e01cc03a979f056e0f9c05f42b7ad3e02fc1f0980304161a14b198ac084a311dca9541e3935a0566c3d8ed6825b24041d38113021a30c205cc07504a201544808415214e079c1de810f05320e9c086807300ea02e4096815903c6096c1ac82b72b1e1c0cb2084af0efe07ec0b186c90c0a53041e8874f1a9252cc21b42b780aa240420a90a7017202fc0ac41e386a25fe20acd0d11cad04b605c80551202105485390d106a6526c72b40b980aa240420a90a703ce043c14c83a702260434039807507f2056405c82db244e0d4c12d949b1f2a3a746d681e3229e04b47e241e381fa208441487d70fea413c0f184cf056e3b221bfcbc7287102e608680b902b201544808415214e043c1de8299074e044c08f8c31181e3214a1c8dcf1446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190e1d3818104521c346f583bd05324a3c3d38315214e1cb4478827909e6045408f80fd0a5e1c3c2709463277a166cb3e4279862a429c0c08115077a0a6411483a723a2190c3868279251e17941e487d91bd65fc43d3810f0a5e1384a2e47d99e0e26da386c00f002e4fbc3ec4643877a0a641148055275a190cb17870d001e005c3ecc09d233d1c3691982788c874eb48538521053208a408f83a72fe660d43a682790bd237ac3a2895c89e70b6c60b4315862a0604bd8811f09e626b41a9834d143513ce1de82990452047c1d382db05ca1d14b188b1f14e24a92276d47b18c50c5614c83bd022a13b43bd92b7062913b608f85610532060413289ab137227044df919d043645e485b4315aff6060618a818086d7050449f4315821e0a6408f89ab13720c5485388f118d2270c1b58521137613b41e99329083113b68df88b328410dae4e0868b136a4feca93931b19a50c56bd8810f07aa047c4e08299135603f44df836b062a26d21b5c0fd137e086c1ea811f13821a2c4d5833706d6144485443d5925e36e400f8d0286d70fe410d836b237e226c4488845118244549f48d910c2647c46dc81791a050dae1fc821b0f7216cc07383a507a6107427b8d911182422c4489115233a47ecba9809522da475c3f181190fb10606bd883370532047c07e89ab13722704073868b159206044df87b904360c544da80552e0224fc56085611d964d1c460908b222a5d4c672431584361ee434583370a360f5428c8c572152270c4608351112226bc8df939d285906064dc85b3053226ac07383a52f620cdc08f80fd214e13dc1b5818118d238747a78ec11b4e37ec72d80890bf602da0c0c4f700aa1484b8089bb127e05040ae820f1bba06046ab4115822a190c08a865d214e13dc1b54115823e0c54ab9811509e613b411490d1063e592ca63945c862b045427991d1062a1c3486891a506a626d4392c53328d51c3608a91d10c8713cc32e89b5137e146c1b5431589e61974670829d0c85045627984ed0452047c55d811521a2592c8d28ce128ee531c1a98cd314ea38742274115823e1a0455d97b109e613b44c182290e1a045463d9701298e437c18a89b528e65e02386c299077a197427684f3079a4fbc622870d22d2114c50589b48e1b047c358431589e60d4c18a44f3af622fcc02a84ed2e02197408f836b127e13dc56084f30d631de434044f388d62ea218ac4f3214e13dc32e831489e71974958836a89db1ac408583bd08e245a4237914d021e197414c84ed0c864fe4be0984709ee10640fd84f3053d1ac6358834d06a60ef408f86810ef245a499f46b1823e0a646ca914d02160ef411483a706fe5ec4323c2e5135913b6323810f0cba0ef414c8229074e11c4061846f01921ac432184f722d2047c3a286e7235217fc3388a490bde107c528870d198213b414f46b1877a11c48b4973e8d5b3d441778dfc8c87190c1b580ef0532312485388f1296a26b408f87332fb2540a321c3bd05320d4c1a68c49214e18a44e18337189226bc3d9815b0dee1c944da8521135626ec34686b111de20144588e8527ae258c49f4629823e27021b5cc65164a26fc18ac11f05320d4c1a689c1214e0b6c19b89ab1372270c4e589af074a039c2d993c50f6652e40ad86f7136a20ec90588ef11ea23b435685210c2622c44288899211618a44dd831523f64674a21864306d63022592cc65190626fc4d688f106b20ef414c811f074e5f643748b251cba459418e815112d92c963748b2529b9320e4df8c698e66429a632c2990b7a312254ac1292f9128c654a8843146129fe08f8a7d14fe459c5144c5da5621c0c14f4c49823e26fc4d591671381282e08f8a091392282c28d9166987f2ccc76b4c3b818207247f094ca986f0d3cb7b40018c2230c48f888d500024f7a618c611080218ca605c5ef2102323c3bd4c05863216aa2b8cf91089245246fd96351f663fac01b81791a85141ea2983d1001e004492643df87b6141c1ef44518ae23e742268f7126523e742288fb68b2f165c36a4c038b521dd43b78b850f4d2f4eb229228979f1e2cc4545718ae2369a5e6c72320e92f1e7df97908aeb17ec2ba4bc58e463d025d5c5f92dbd2b3e2fa94f68adf15bc8ad45138e46144a3cdc79b159d2ea602a841e974b0154c254b8384565e225bcc72317052b860fe8ae096ef1c8c5d54a918af22a4202fc05f29852d961e08d508347068c923493d843624f25abc05512e103a602a80e89693193c89d4983823e260a067c039019e2d0e0e7872320b52cfe3918b488a071e542814a15942628521d5c3ab21252cb662a9020964f0894b854b238bf240c2457c45b115d0bc622d82f095b71814bf048ad8cea22b23f0c2230fc12b3e3698d66930f1c8c4c34acd8f824e32158c54105612a962ff8e80953742e493641c583d60712548c21b23c52a360508278950724fcb41892494a7354c1ac4a518d922ea42f78019096633040b394e694931d2c62e855d2f4a1b240fd912d29cd28fe72d98451c9128ce20c945c9457567c98b49e38f425684298498580aa01f24c1c98500aa17fc3278c4d021e4c2c9c3898323a21de43b6877313c65e5c515828d05325dc44808a8311e614bca7a4a2b84f25984007958493c74c2caff86cb051a47724c2c5ff0c9e4e1c4c1898513c60a3414c948a93c7) (q (ReplayFast.packedGroup 6 0x4d9c172458b9716220c63b914922564ddc224840f16b2331465c90b7197e452c5ec912302a206bc2c595bf1179448e182817f188142de8a48449008218149af9103199a3294aeb888f10564b0445dd14b17b1220e6468c772292112466283d71106220445d888d216e10ac6668ca508be32fc8918c588b1716bc2d6858b096a1d6ca608cb2a24716bc2d681bf0ec2162a889c6c302464ad287fc88d2bad43be26e87751e11439e2d985b12b952d0e02c805716851136224844d194a433e0878b4ea08316cc2d89412955f410455750b7889211842158ca4a1630ff46624459971632fc22c8c76a08341041eb50a997b2427e8a58bb6a1330ff41eb509380522abe2fc8aae87b316cc2d8804f07fe0f62186c44d2bad0afe18682df057d1e6e3ca879b0661420e07787e12c350cae1958323028541d6b7882a0a0e31f24a434dab9b56075a7b0d29b225d29169ec8a449a6b17fc6d98773161534be2288fba99bb58846694be38f2e598c8024ae992262ba42294409806207345f144039a6a100c20384088807337420184011a5d337666e8f6087e3038c1f85067a2ca1ba20c3c06f042e231446388050ffa061c0f68dcea0cb01ac20e4e219c42106a82dc22300aa032c82a503d80c63a7a819c353253538fea4d8e3ea06317ec8cb82369c6f48143108c0a93db27b4a2291d10555359694d8ad4879b10541e64cd79aca335c71b50218d36075a61dccc703fa07ec01880771e2a4cca391c723187509e6391827898071c8c6014c0b8e46302a58fc723163d286e3918a1a9e271c8c78942af8e460aba808c72330350ad639182b48fef1c8c3fb432d8e460cb22a9c7230aa53f4e39196fe97871c8c5e146cd8e461b32050c72301413f1639195aa96171c8c5854fbf8e4654c256fc72315bd20de39188369f471c8cc474cb18e4632c27cac72329e1151639185449f0f1c8c9c84f7b8e465e8217ac72305e913b639184ec9b571c8c6d54f698e463e8a1bfc72306fd3d163919124950f1c8c5434e758e4639d27a0c7232da13cee39192be9e731c8cae944278e46109a797c7232e092ba63918ae8840f1c8c1034f2d8e4653f2795c72329093ca639194b69e4f1c8ca054dc18e463702571c72315c52b363918acc9e2b1c8cb7e4adb8e462b6a28ac7230a293c36391908295f31c8c57c4f098e4661e2783c7231e751f8639187e08cab1c8c32a4f018e4646a277fc7232fe13bf6391979e9df31c8ca1347458e461d12613c723184d19ce39186728f631c8c3d84ef38e465df276ec7232df53b4e391969c9da31c8cc2a4ecd8e4656a2764c7232f953a9639197d49d431c8cbd64e9f8e465ee274ec7232f391cb6391872c9d0b1c8caff40638e46018a740c7232efd39f639190109cef1c8cbb04e698e46532a6d9c7231b652d063918b408b6b1c8c2da41f98e4607e2071c72301c5331e3918cc699831c8c6604cbb8e4632ea65ac723196932ae3918caa991f1c8c6474b898e462e2263cc72318f1316e3918c5a98231c8c6084c0f8e46303a5f1c72317c532a63918ca897371c8c5cd4b8d8e462e3247fc72311fd2dc63918b7096b71c8c5ad47a78e461e9a105c7230415397e14890329c831c8cbdb4e2b80fe33aa714cc811ecd389639181c91c5e073c0714e21883a4d6270fc40f08e520d617f88349c0b2ebc18183be9ba70e1c6ee4dd18e660efa6e7c21723b136ee098911c9b6b095c1504dad8432485a501d67529c10b2e54f82cb142d03ee3918c2b01f631e22beceb7140627ec2be89fc9b2b14cc69f4a99851a2a626c8c3bb06b9265e10d820f132d1e1e28c862b0f0d362609f8ddc976b1c8c2a28c9895d717dc5da4ab7956e2baa6bdd30923892c469068b1097e31c8c26d97388dcf1c8c373485f8d922fc2119c85f10c63fec413823504661764001826c8d7f0bbc01586be9af30fe4bad4d7385c640f26b8cf291f3e112c7dc40b9a51a598405c4d6788c6578a6a8cb7526212f2e5e5930c9a2318245b9496992d20a9267fc05508220592546c723151933b630283cf243611e2667d8810ba5328e020803908f9321602a94189907481c20c4c65844a0d52631c7230ef2109a283c45f0a0d161e2fe8029046e20a422d882511ca1fd44108ffb27fe161cb974a8f8bea4942407c04d004617d4309840b151d161e108845b206e3fcc980972f2c9a161c3d69127101e41c25d4c6c925cd2c963b7877516f92c7e2ff9587222e32d256ec4db16a929c69fc986294a3016c9c48055222129263e391868ea31d443a6965a943724041dd8cce94170e8c37b9378895b136c25649cb86c226c24b1c17302da41aa4aec455207512b625680172c1d02561b080952a8524be205968091eb119c7b748ef95ba280a476cfdd05420ec492f94c683af08940eb42018f720802459cd8b03723cca44cc03500ba4ce441dc05500ed20ce202804f21cd20461dd90a502291f8e1dd90a503011f6686d96612c565eba321cbd72c56436a279c36110650e9e01d8810862b117c9b04279971a575206bc03b01ad06065f983bd05320e9c0c08315214e09e42798643275a14843ec8b992e2217a42f687e3291e1e9a3f1c7112c5e26b23ecd7b1053208a41d384ed135a1c361a6967c8c870e9c114829903020c54853827909e6598408a811f01fa1c346f5928f0e5a190c0878e1d2ea9) (ReplayFast.packedGroup 6 0x2edc20282df26fa228c88942bb85760f3c63b8043808600f4186c40f23b50aee13e83d902ce32e45ec8cc50e66102c1fd8bb7097e32cc36484db221e307c1738d130892131c65f84ad057632941868ccc87f7059c65c804317522e9c65984bb197d09f613e8b5887b3327402143d78c9a5794234972c879f32e40b3c27d0952059a13ec27d00ba412c0214167976e059c1e78043039e00e45f28c77265232fc25a8cb2879f059c02183cf192e03148a48c76879f09f4021803909ee0f3c5f28c77265218148958fc90b9e57ec829983a879f09f402180390392075471292e318ee010c302912b1f92333c2ac95fa84fb01ec646416784fa2edc0218039079e059c0e78be4879f010c095803900f6026400c80611919059e02186c921da059c1e781fb0136033a1e7c0430d9243b403d820b09d22fa42608c9a82cf04ac01c8be50392073c24d92c302ce082a186c88511120c3213ec4b7196501ee2d883cf00f609f41ec83d719a22d7c31b8cd887af0f6403d827d008632e45ac83d702fe2edc2608c4102564be465f43d9998a09f41fe83fb07b20f3c2fa90990fae23546598bb707fe31046458a5117ed0ffe18292e487fb01ec65c43d980f632e41ebc4c504fb0f5c63b407b87ae0f3c0218c77196601ec2f285ff0c0e33346628bd907fa426444087d7111a21cc18693a5194a115c6068cbe80f70f5c63b90b107b22d6413e87d711aa21cc440888d008600c403d83cf19660f5c63b83d30b5a33143088db10e261b24021932307fe333415d8cbf0896131c6528bb7013e31140958c552a450ffe3648043061a11621ecccc507ae31dc1ec87d711aa221c41583ff089a0f3c65986c90c2236c438992c10dd614bc2998bd910be599486089ff188101ee1eb8c7700f62d6401183ff07b222043eb888d10e610a203dc043021e09f43eb8873089a0f5c63b90b100f509f61eb827d18ed01ee22483d718ee4e945ec807b22962fdc5db9041005a22044468428889b0f3c65983d718ee0fe42528cc50bea426444087d7111a21cc2268449274a5a1c854444d87f2010c2d685af197e32c4666830d089a137465245af80aa010c22586b5194916b602193a520be2f6226ec6c900860ae42a189d1181a2f4c2d084dd0eea3bf2252c3d7258d11666528457013e32fc2a190ef13a110a602185b30b5e11241e285d90bf210a4666846919490f5e1eb860526b2010a1ebc043007a18141fc8cc507ae4c947f58fc91102333422490ff19490f3e2528cb900860f3c01e92e123b611645ac83f9111621fc87343cf879e31da252c4b509722edc2529113080911660219329197e18142d993251f92116466644a5914222341e780430b6631dc9b293290c0a333465f8fc908b34da465243cf897612fc22c83cf222511665db84058086307c65f82ff27f90f3e44f887f04fb426466241d98bfe1dcc3388cc10bdd010e5c5804304fa333422d83cf176e076460f812910060bfc5ec8cc52a42102c91c8b5883b32e2c13e8ccd08b20f3c5db80430bf216cc2028117024632cc364963f194a21840ec875b2d3110165c5827d199a11641e78bb718b2010c2fc840517b235cc41081d9113a129415c8cb2894b16bc2d895c6880b0f3c84f427d880a09f4659440588b21014662427d879e116462c8bb704fa307c02185af0b62048c36184b7094a32e4452882b0b5a4bdc182830718825b845ec45ad8e66331462082dd12e622ea22ccc59197e2e2c0df8043097632cc2608cb9079e2edc36492e7191a0f0422c90b11176010c5c585b30b6217f49d291eb10e6001caed43cf80861cc402183cf098a32e21e7c7b7199a33144418c8d079e32cc5c5804308b617e436483c10b6216b456e84db026627445308ca508ee580459083f90b92172c76848839716010c01483fd155d1ede66283cf1966010c2028731898e32fa202c0430bea17fc5c5877926461014652960107f2101c1fe840b197232345ac872f00ba136c5308f68880b1194326939f002e58fa1e7c4bf00872e2c02183f918ee44ac30287b7176e33149759581079e2d643988011080a32e46468add196612f465f92f108be076466647b798ee1814b0b80428e632d642068cc483b332940ec8bd88b173c04247d493196a2ac2215c779196a60a20ecc5b3085a223c415953c81e716440d0822703b1010e2c58b8b18ee2edc079842b197e06ec2479621171632fc0dd848f0b6616bc2d880430e6226744cd85212c751cc65c58cbf037616bc2d887b722de264c4d08ca508ba58ec66696352b620692021c1bb0c0a16cc2d885ad133e268c1f08c8d07a200dc0218b5917b2439c0a288871056551c662448f8c0a16cc2d785b10b5a123c1e38731133e26944d18431307a496a398ccbf0c0a56344f69323097a32ca247c5b30b5e16b44c689911896263a215c7310892117c2358ca5199a10ac447882b091e5604a9e8bd8891f2edc2d985ad1106123c4cf81b918b1123e22f8605117a0f8424796190d92315245ecbb70b6216b4b1648838b5e16c42c688830f6e05044d048838b6616bc0a0899c8e631cc45db40f3976e077c07987319fd6220c01b8cb9095305e45ac40f38c0a16cc2d785b10b5a2c6422f85950b360f1c5978b312bf603cc254873091074b845ac8605176e04ecb1a8bd9198a32341eb888702ee20ac62095470e66))) (q (ReplayFast.packedGroup 6 0x17fc33887a10a5a5f5c19c879d0ee6139456d83052dae5c0a272c779026e11d217ac779026e3f440ef83fb0d8a1e743b6822303ba0bd433881d92c262d5cb5e912b08e90bd609b8779044607740ce81df21ba3f445ad898307f64b6c78c833904021e742ff876d024e4594be7867f2292130413382f51a6a4924aae42f5801a2aec32e84ef295e0fa41f692972fba29fa133d1492f9e1de42968d9b14b104de10086c50ef2049c09b81cf039200e4133810b1cd2032c39182f515761c42133c13726ca0fec96d83390bfe1de4093916504ce19c43d0852d29a5099e09b936507f64b6c19c8779024e459428984e529a504de1fd82670f3a1dcc27882232e6604dc08a83be826f1e742ff8201026e31343b68773024e13ec2ecd017080a0a8227dc4f1021e1de4b8c80150bfe080409b8c4d24121b143ce812720be25a480b825505b20c2437544f1840204dc2ff87792e961dcc1558b67044a0efc80782a4826f1de4ba583fb04021b143ce85ff0ee619c4beb81f9019603343d084f109f649a47898bbf026e0a9227dc20101963cf2278cf3d16810fee362879d0ef2468c7ef96030c9a186c385921303be11a46e54339824e0ce42ff86710f424594599433984021b142ff8779024e459462683390c36580c2f783fb09822ccc1f48c5c89833f44abf81df1c5e48ca1fdc4f70ef2049c8b284c107f64ac2276c10b0fc10fee41c841e86731de426084f7024e459420b92b0847f049c37542018d8a1e742ff866d159a1e8433b811f0bfe1db43b98779024e1304ba6960b047e13ec100423fa34642340ab81f52a910806aba94d2824f1b74100876d024e19b4ad08cba824f08043b687790dae1b7436f87bf22ca049c74e87a716162f6cb6b90e90e025684bb197972c0618e49048b1b234655d42608339047e452c86981de86730ce41fd884889834c949a581de87f761241e0965f1e1612dc7778ec505ba273a19cc38514ba130425a8f34847f08fc1c28a5d1ea612ec79b423f9eae3df47318fc31f7a3bc476385f50009049e10087790dae1b7436f8d9f2b6e0a94111947d019632249668127047e06840208974865b3fac0088b54847f003c82342018dae1b7436f87bf04021d34904823f0e522c2c3498d9f1bd6523c1528c87044613b211fc7bf0402603c2cf92090e9a08fc04e90391bd63a741dc423f84024a1436f92090e9a08fc7ea8c871bd65efa11fc2010dae067c3a686dd03ae4edc11f8e9d1b3e445c153423f8402067c0eb92090dba5ac470095a0840308fc10086dd0dae5b5c42e423f84021b7c36b96d7047e0cb4b11947b04462be41248338865b452c196823f04025b5c3df907722ca0feca9a8fd109e211f48958b5710c913c636f8c870f7e4524784890508510fee11f86dd065a1b7c64382012dae1efc83b86d722ca15842cf876f22a63c243d395b71b3e10a46b08708865b08fc10096d70dba1b7c8b287030e5248142cf9153017e375c214423f840208fc0e780392dae1b7c1fd82ab021631e211fc4f126f60804b6b832d047e080408f86d70dba1efc4b483b91b3e1ca43d38b710ede4314b8c44f1847e0804b6b86d70dba0cb408f89691b3e405a196c3fb055508fe10086d70dba1b7c3df92f3177e02746cf85e90e922c2c19683b90b3e40e2100c7330e561efc83b86d70dba1b7c8b285d909e202b41fd86371b3e1e9c5b8930d0ede431437f8225053208fc06280cd243200640ed8b5b01b624944df89c1137a158c10046ff86aa095c80b423f8f7e41dcb8686df0dba08fc3ad916305324c24b3982e52a7d18de27883fb0dbe1b7411f85d90e660a84152916302164c24a5a8ed7135913c636e87bf20ee1b5c27882a10c6e56dc37f46378542089436f872b0f7e41dc3d3876f0e92077cb9a8127190e01048aa908489e31ccc39586d70dba1b7c3df91651b3e1e9c5b8876f0e92077c78c8fd12702321c96d84f104ea28d414b8c651c52294409380412282100c53c8a5714fa2c5c53d45d98bb2459405f45d98e661cac3df90770dae1b7436f85d906aa18dcadb8d9f0dff445c0c082a48c6f1efc39591650f4e565c14e45d9a86205a441e90231b3e1b543d38c810669010e0218a0a8b9f010c4b145b3808625ba2d8c04320d516be02192608b5b010c90745598086205a26ec043102907be02181ee8967010c40444a980861e22252c04311a5116602188ce889b010c40e444b80b249da214ca3b1516299c28883430441101679d835a87ff26fc68089ae87f743f415dc2bb07f61b5c336876d163d0fee15d85ff023e0fec64c90d92b0e391c37f87010e06193433780d516d20ffc2598405264a10a4aec8b2d2072107a214d6a5294a5f7458a94d2880b0aec1fd8c990e061bfc08f95870cde2da486c864d01aa0ffc25996a517250ffe0d08b7e87fb2ef4b7443fb8576047c3e38729191e0fec58f85ff0d065d941fe807f26f652721fec5ff0f8e1ca4647868307f60aecbb293250286187c51943fb8e520f663638cba85770aec1e7c7c70e56323c2ff86d7222e1ec215dd14d0e66047c99281651b6604d413ed46b1369059e6968d4b098e33e203dce9f0285010e03d8c8d02ce32e40218c7704fa0aec25d8cb28577059c65c804318ee2ea42638bb684fb09f40b38cb9008631dc1ec8bd9057631041e78cb3175205dc5db43cf897e) (q (ReplayFast.packedGroup 6 0x1d43b385d50f9a1adc11689010fda105c125805d20ba187c7c38ce71bc9092e3b385d5045a092c15047ed8ece01d48f095ce84971d9cae7807523c21d9c2ea81f10d6e1f3412580752bd207d414b8c71172208b4480864f2b0e573c20b87ed17ba5d94b4547edaeda44da3b3c24b2e4901d61258075083a107c85387672b9e17543e686b708d607d474082a10c361adc03a83b90fda314c1d880672db51fb66738d4f06b51d9e853824b054e1d9cbf389ed1a0d1d9e12581a5214e0a9c80387ed0d024e1cab9896b15621d9c781909c8fdb1f0c3bc85cc8497047c02a95f90496107a3f0c1650fda1f8415047ed82ca325423593af1e991f86235958d2b9e477c1ad840f03e6505c456476782ca11ac3b386b72b9e103c33786b911e2563430085ef0fc21e54c41835b24aa0c6486347e1ab1a23c469b476782ca11acab345b780aa20420f7c03d1acd06d60108d448363047432085fb0112009c11d90b3233627942db88211052209406f87ad1ff659243fa87f326024c143a081bb036a06c43b3890d0ffe07bc02581068f6f480481b47a18bf64cda252c84509491e265d18b748f0300d481780768e632c345ed47118e223c0433e87238ee61e9a388c6771b651c2e16d8db28e1308949344701956a49f237fc03916b652ba34ec52d077105760ae94368c93049c3244137826e4812063c1cd018e03047f08e688cff1dbc3ba87a68c930cdcb6b8d7e8c6f003400987ed238117ae3e0874b20ee04dc3d345978d321f04ac9977119cd01ee2cb86970f8e57cc91582a1202a401c1f1864d176a353cac387950e0a0664209807a8b2f047caf981650542405480383e31a9e06622c3c955129e247c70c89528a2b1a74350969f0bfe5f9a27dc141028a25e2278c0f70a92152c28a44ef96fa4a42272c3d320c908feaca82a482ab00fc30383072d3208fc0aa44c1a2920104365883505fe167cb2d405780ae0164795444b8026276a21cd64328ad106e20d86051c4110a60e78bcc87f7095495943ed8f2a1c0c7b440cfa052112c93b8057019d0e7e22b8e5886af008467a43398fde4caa18ecd711fb10b7e16f828119a909d604e927e82630be4365827507760a640988351240e09d41dd829902620c641a8831d0bfe4d9a098c2f90d964eec09883591dfe2a3218ec2f9152a0a641dd86cb06a20c7418d9233151a0d441dd83391f2a042ca3d4339a462047c49f9441067201540878e1d19ae37bc6e48e0f0b0e356a19cd441127e53bc08f89b5138226b40c089c319061ecc107947f1c7109d617c835d05f21b2c36e872b0f7e0ce418c82a11b3e03b45ed82970e9a537c13a433985aa04c400b8f2e86670bd40a1432989c23c3217acb7d04bd0b666fe820182ee35120cdc12722ca1b2c10085e50dc6181416c938120060b5c7ef801703360bd419483330b3e2da47ff8d7508510cce2f28fdf002e0ca40ef847316d10ca6222859f2a6a48ec15542f584021b8c16c819b024e0d720cdc6cb05ae066c9c0822503ae0e7c0ed42d9a412080430286e3024e1b2c16c82f51faa482410086e30bca049c6c8831b22762ee217ac19f0e9a482410086050dc6179409386cb05b260741ac90bd1f0a0c6c89d8f1485b35b5c8b296eb05560a841448143281a3b6416a4201824e1b2c10087c105ea0ca42cf93670dd65b5c16c9209058e317c47983b3136d0b6609386cb04021f0417a8329222e1dbc3d39367073a165c2cf826106660b643e0876f0f4e1c3cb6b947b0b3e41dc093916505420a5c62f83391fd61e042968fa1136d0ce629683b91afe00dc5d64333802200547f5807702850986193861d04c2005462d4329b01e4e040ef42f584021f0409391650652481441f82f5301e4e04b69974b06664c2498f913305f2005c7978ed907620ee47ee956a86670ca410087c1301e4e04b6986cb240a302c17a81270dd60be46da833286531b2c10091170f82049c3b781d3204a4d9c37587a706720ca416483271e2a30440a180570062006219cc1d3039a167c3e0903d028600c49e0967885eb049c11287c526ce0efa133cfe32571080609393671ce107463bc87730eda17fc09b87a7197651f410081df03a21b2c9c08d9f23e6438415341d184ce049c3b68773026e1e9c17a87790402077c2ff91650446526419c835d03a24ec219cd7c7077d099e3b681371976099c15242f58ef208047e8876d0ee604dc3d38cbb0bfe51f45ab82a51b3e1b2c133c76d0ee604dc3d385ff19762a643bc820103be452c7e88f19024e45946cf82910db6479c133822506b20efa133c3571f9a2952100c76d0ee604dc3d38cbb0bfe51f4065846f04ce0bd410081652dae3d9217ac6cb1bc5099e3b68773026e1e9c65d85ff28fa11a48d180cb0ef21b2496d8d9f2e960a9c112940084031db43b981370f4e32ec2ff947d019a03142378779024e459413386db2a66367c10042678eda1dcc09b87a7197617fca3e80cd018a032c09382ab054a08941df829114a508063d38c8f0c92330421c8fa70a62534a09bc5ff0402139462692090ef204dc0ef914905ea0fec96d83390f3a1db409391652f9e19fc13384c107da34d418284532dae5cf21f6cabb1e3213bc6cd85eb07da5f7453a44e585ea1de409b8fd103be0804362879d2fae07e47ea928509ca436c6ff44e5a2ca049c3bc813703be) (ReplayFast.packedGroup 6 0x702493c92713a525e63e082a1202a104c714814292df149c03a455f8bd23bf42af496389723c6a39fcdaf141107de0fb95ce8c431adc65d862120fd0b2e4948a09141e0b2c503821f0e7e47fa4acc1df0a0901ce0398c2692af0274a64494f8c0a4f92486c10f01a9241678e84c51ba923ee17682e91bb9234e018827516862272189c15b062616c2467ce8924423d7245ec58513510d0e1a1898a865f5f4419748bb8dba5d62456d5f5210d228e451802f004e362a452c6df0b3e0542451d2a91c79227e99d9053272921c631f9258891b12346078b710dd9219609a890090af298c02c47a98c0a1b2c88b4025949e35740128db68f0f1a6434a8697254e5332104c00f0026321c10446ef80aa429213bd0c104ed13c6394872f032d0fb6ab886ba86db0fcc29283f685c31a6434b945082b31ebc27882e10a36523449f815907da24920acc3f9026a23dc1fc85bd02b10b862788337068e0b844e1929b12490b8627887af0a3601bca0291cb2482230446380ad127e215c3fe8dcf03d607b47a3813905c20bac7c2836d136113c63d782db09e22b0c1f644f185b62b0c28d84f10a3647b44d944f190e229bc08f893087db146c0c3940486d71efc1f680968437089c2cd81da826b04b4181901d21a61f8a096c229023e0cdc1de8299030204b43a781351c3a086c4788c1d178a4fec12889b513862704a778cd30f660f4c5fe89bb27a613b41b54251af8203dc27884671e11086e09a833702b3047c4df89b51386270410d8786826b0d4c63489ad0e665ec44df89b50a362442096c18101de08a43f180eb04a21bbcb6a8135025a429c47887a92cda19540a8893f28823b4c4d68ddd17be4894b6c412d8fc61bbc09a818101de08a44d68159053a04b20acc7330ddd04b609a96d5025a0562377c251030203bc3f193ef01d6047c70e86ef256221941a6889f114626b42988f591cca0bbc7044865823e2192451c7e3023e38743778299030229c407783bd04520d34a2381690e1e0dfc24494ac8ddf01ac08f8337214e1ea427b893f1386270410787b3203626bc1a68189135909463f181810532047ca74880703ce4cbc1288e1d0dde113c1a6811f136e11dcbec847484a359b414e82510cba3122377c7e3030253a40f39733023e0d6406c82510dde1ea4b3e48a1a7f234c424a489f869a08a42e397f72f8e3f8454344af827215840dd84ae80ef33fc20b40598c2a338403b861525d6016420a8f4b14a24c946c183f91e9e38c44208e83004e55b4445c7251f99185602c888b0c12185244ed107013a07240e794ff00325de41458b5a911b18448f8488b96e6016430a40779a22377402c92eb082210541fc8f4b108201da442d6890dd101de7a78e311e7e3bd4176802b2839016697588850822015401b807700b23aa420a88831b1d221697584151106526c442488980b601f2442d2eb082a3d2a441d0a7120118569758411082a015401b80771db257a402c805b110618147f586151e96284ca4d93992cfe1b9230ac2db07f21c4c72395f11d52185405f93ad0555220e9758055006e01dc02c8411082a18147f59057110a391c4418d8e910b284c7a546158c2a3d6455e8e3291076204b3f8c0f2cb5220602b807c90833bd438e8f4e907700743ea87ef21451c96020975c8d3b19a48228c2c82ab04ac36481548c334144a0e828186820a0226ec4dd10820a1203ec83b00f900d601a910500b6261224bd4e114064b4a15ad0eb03ea43043e28277054a1a8c15a85ff0eda3a1424b8aa512763d0494644978c9e193407b971c856b0a9486082770f8a0ad4327864d2fa6125a15ac2a50f8a17fc4ac42778bfe045413b8619255d09de13090eb03e604540fa82a5252e19c49648449056a1f141fc876d2eb21a743ce8d9f0d921b2c36d91a5139a3c7429684f5081e09da34ec7c521d607d415292970ce21db4bac81f325921de40f896d7052e24ec34e95e920c631c46a48fd50a5a3c746ac89568c330984875811503ea0a9494b867113c61c8c28ac5150a650ad608a82610f8a43ac0f981f5054a17fc27b92970ce20ad43b6861912762cca30cc4f71b3e2ccc364943284c304543e282a50522098402d87250ce219e4720861921011c9613082a5157643cc39296d701aa294435885048e4b1f143b68f3a84c31f1439285e50ce2323c13096db26aa2202130c2a50c321c9433887c5191e0ee4bd182910bca0a2487581f12bba098451990d126963f3418489ac8e4b1c94b64488182ca56cca2e4725854a0a443e2861d981e07e208ac1151a19186630c861d0e471db439146efa44e0c0c09a806b066e1c943778055256229f45268a8104362a9c70e901a8e4b0fe43929227060604d4432c06b1c3a26fc4e18ff7135d1c96a3587330e49218621e91b490bf07cc1018f19202121761828db2816b02d449f4849aa9e3c72422d52f0512497a41ed44102a2375241ac15128823ffc6ea481d8e0a309a269c6b909a50536a04814c902f1bcc39d87ab089a23ea40ac02f19e12046016802b27b91d4ec0889fa8a9f1114b31854f0ea642b22b9c10f198d108e5688ad715a625e421185731f3503462ab933b01a120266a095a71f6d04ce09994708fff26045ff42d585a23ac416a47ed948a3d423b3cfc7011f15dc2c18a1c809301240479348849700ac1778b5080eb)))) (q (q (ReplayFast.packedGroup 6 0x35fa0e0d007137102be2b089bf127e26f42d2841b1382454446387fd118222d446288ab1162168c27a89bf1386143c4e091511186203449f8193042a05040e088c1116a224446288b101fa05744dd850903da03fc11f89b9015e468425084cb0a7d02be49f80af016627044dc8de90bce311a0f6d3c303da42fa284ce1d2cd614cc03f8d4c89eb050407e851102ba26ec27a89b52cd6373c0f693c289eb11242b083f90a4a1b7c91888a51b7a13320aec56f0f06057220dc93f0b4a05042d186a7089226f40c989bf042a158420d84cb0a22170446088c3118e422c45a880d0ffa15bc3f489bb09ea270c3da85130a12557c34b869930ea26e446889ab1a4e22a431691148a271c3ca5889ae8a131f043b787a689eb1c0c34986df28e5132e0a082150efa14e42e288c511561444265441b828219dc3e08215083602b427a85c527da231446087390f0a22ac45a853d1376144493a84cd13720f0434b962708ee10cc49d44f5842a1df445c88b51182123628885c08837064c10a891b03821df440543ab8ede16920fbc07503ee368a165c22b21824152137c055045641520b1c8f306b63c720a9c5e91a2d03ee49e89370a1228b406f907d0ffa231c4359457180e29b2031c0632d5207240e7803918ce03ec0b1918328da1f2c9718c7902a630ac2b996a1024e470c395826f083e51ac6c6426fa256181420d848d07ed058e0e780fb00720c1409391c30e5631e41aa805f1c7504de4ee89fc81f70c140e7803918f2042c1ac81cf007231e464380f518ce075437481370596354a07ac11f060a59cc0e78039060a31e40a982e10406321c0e48c6701ea57c40e781c90072319c1828c8718f2080c07a815305c2216c1ae40f5823e0aec337867508d20d741ac97e501ee0a6c1d5406383aa073c01c80f502c6018c08f924b0a5a1cd4af9918704de031407d83530541018e399806301ea24bc296406381ea07540e481cf0182043cbc9835d1c5e38941ad806329b50dbe0be841884df00e4b3980d30a260d3cbca416381ea07540e4873302c614bc296826f22ca4b343404163823e0aec137852e81eb03d40b1830517cd03d601c80f5060a4b8a07ac039039239a40e78c11041603d41b7946709ea14cc13789792b463184152497986de5a6c27a436f839239a428981cf182203d40ea84e11c4a0dbc1de87330a66103c0b28e1f07c23bf4223908d182d0dbe01c81c918ce073c6088e2504160dbca23835486df0a3c9fc40f583aa00e42918c6701ea23c41b740f583aa03d4060924b125f0754ab340f58392073c01c86851c5e082c7348e7d01ea55da425c84b02c922ee38e89c28f7b407417247a18f8e0aec98c47278f822f2a1c6c38d127d1c463df88ba8b6f16dc09a46d388aa1e820aec4ff02b9196e2fd90368c5b008c49740a58c9e0292257c795095d155677e855489d3043c831445388a62402097c12f09d100965b280248c4307440cd444b801a112a1abc02f06ad1876302872685eb080c17a45b980722b82170c11f05c110a6182833582a2305c0e8873322ca14b4b4d93e32dea066c1ac8169066a1f1483b92db13021e7c02f8429094654349fc941b1856321c6c88e771946103c9198447131d162e949819f0da60de228ac50b165102f622a80bc8a071484281406580ca347a275d2fd1b8112be3c68fbe85eb07cc73a42cb851e0a9202bc05721c9055e165815705ea17fc970807f0e9e047ca49842b0a990bd63bc94fb00fd055e16592e1095e0bd402a8527079a43047b28156879b2ac4c1487cd0d6e303a165c5ff0596162c97083cd095f2404229805502c9114e09a807e879b0b2c17a8969079a01fc4c1810d0a2a0a5a1e6c05507990b2e257811f05ea17fc970807f0b72104c65886210e52055c2ff865d0d064c8c326960508a60b2a257c11f05ea17fc33b866f00fe1ae435b8413181e620cbb295a117b90f6636283d8894f47bc15242f59cbe12bc27587730eda18742538cb505e915364b586812ae657f22a2c5451c1a37bc25d8e028a8b3de42638fc089d712bc9bd8e5f0bfe4b84275864d0cfa047c253807e89d711d42a244afa6f6397c528803525c21de46588db308920b6c21586a7023e1ae4337807f1f465d7c1fc87130c1612bc72d92e1006a29449bd805b00fa006c3bc8cb1089236cc16d8e5f08561a9c08f807f0d723e8c33783f90e265d7c30584af180238f2257c4af09d510ae3bc896b1e0210aa275cd131ee112be2fb862c894f12bc4db937b1cbe4b842ff8475094e19343de8710895f4dec72f80552bd24b840b285ff0892114c3268c45088a5f3c34187bd152e25e2253d37b14a2077c970805502ca2fbc18486cb05b6016c03e801b07f217fc22481f908ea1934b01867d0c161a9c25784a71922344c2a6893e894f129c49f44afa5c237746c184af0cb50f3615a82aa85eb1db402d87731d3e0bd45be87790bfe01fc08f82990f4a10148b484ea82af262c3b9877902ae5f1403f415793161db40e887730ef217fc1e6805502ca03545418d83131a1b6c0ab97cf131d055e336911715c60eb44bc8157131f114c4db498d8bfe48cc3758b0b1cce51cc36586992755262e394911f184d15162ff8abf0d06151455944e989d25f0cac84985981e580a496c0b5125917ae15082ab0d3217aa0c1c8c511862014406818303d2) (q (ReplayFast.packedGroup 6 0x8aca8d9168891b0e4c6c44485a7f2084a20dd00705410e0e6f586ba867f19dc752431f85f2305a16ac10f00625d1a166c60705fa47d2142c0731709082652089ac83f326fc4d689c5050a26c20acc9bf135a27140ac89b481eb270410480f52de20cdc8b181f8855b049c6d941f9935a05142b089bf031726bc288881281eb5bc419b829b22c6089408f80f503ba077c0c58139135626fc49289af074a037c10f851102b616ba07ac22522c65bc414987c703f2327407a864685270894384806321b908264e088f121820d4408f93ad00fe487c8b2829b044a1f1c14989ad059a07e4104875313d60ab44ef4209844a43042c88209243e459418f41f983f232aa104d21f05aa027c104431fa75a0c7c15d91d327cd0c7eb1896212d1635f216ac4450caa1752149c7c70526321c0f194c5178e4f1a166c9c5071226c2149c7c7023e067c89e82bb16d25c4c35d948f05a90a163a0838924d509e6a9e92c11f7508f619f824e843b4304aae421387f200d403f8cd2806b334c08783f910ca0a14a3082cd047a087408f838308ee11f413c8837237600d49a2852b02d215242c9859504ca108427b8cb50d0e0a3494d89e111962c3c4f3917b2ab221b44a08213138d00d607e8cd3021e0e0c224803505250b865508cb484f346ec05392dd0a960b8201accd3021e0b341c1847d08ee0fe408f8865050a044c01a8279063e029c2a5934524c6405a1ffc9130eaa41ca1c1c383059a334c1fc8865050a08f4087821d237626dc48990732cba533465a438399a60fe49f7423d859a0fe46698865050a047c11e980127de51840878373277a520c8db895a86e7047c68693bc847b334c08782cd08fa16341fc8865050a361c23b8449022603f48dd8293047a09e405392dd05c3498c65a42cd99a6055c8dd429399be214ca1793ff2f350a1666996130f1e4a340898d18847b46ec66983f9006a5ff410e9461218223ca10ec3f90a6646ea0fcc2d105c23ce20b2c07302c907ae32b837283d34ef46f841db806601f45bc874e822b00849608b9f10420d04a754073822a047c558811500e6015408f83b90bfe13c208ac11503b61efc0f58671023e5d8cb4f8f0118860a820edc073253504560ed80730ef207ac02a81e9045204541dc90a52f2611a491e41db83b607aa0f4c07300aa0ee4039877929f607ac3388679023e3c043b981e9106907ae08f81eb00aa107c63184190bfe3c043408c2728fa32d4a7d97cc83d7047c8a486810ef20744992850483b70154a8b407383b61db43bc877300aa260c08f8073083a107c66081a503d61e9474e9733043907ae338846f2d3e34ec2db835c80e7076c3bc94fb02621db43b985ff0e6607ac039867103f207a4364835d06b214b414c985680e7047c03941eb8e66076c3bc94fb0eda1dcc2ff80551306047c0f587a517025f3c6ef821d822a17620f5c73302621db43b985ff0ce207a41ac8a212fc907a606c893b0a59076e2ff811f03b655cc4b58edd0dc9076e08f86e6838f04a494441a78e9a50aca14868f0f4e069c14941c59cba344c7b9418f88921a04489418d882e055c20c4163933222f4595415da1a24d6a083c243203a08f40a1408f8ac2041c047813d2dae05748b289bd0aca26fa09ec107011e45942bb856b142e06847ef85eb04460a84076820b024e27d44e1949b09fa284426f816902c5023e0c68107011e04f42b0924b0555063696c808e83131a0415d870082bb08940d0921500c6076a09ec4490ece041c2b0813d02ba160c478811f11de4b7c2908a14827b15840838223027a5c844e1415d820e088c2b09720827b160c2b088f1023e287c4fc85170d65041e224894d0b0a04f42b08953020e563436f81512882252c1e184492c42379a083c13d12a61f0c2b089c3020e25844a54107827a254c2b5895107f21124a41891f2fd205744aa8a8301aa041a0aec9c30f6616ec10e9019031225244a2962f128504f62249818820f047c1fc806f1c5502ce1de8900815f02bc49f89bf0ac202cc4d99177122a0e0c9d78ac31362558cc2f40b3815e24fc4df82150ac2057449280b30b2626dc5418141020e04140f580df295226ac3dc829b1381041e10a87fd118e1232059c15d124a02bc29a893f137e08542b089c50f5e479446088c3118e422c448880d11be1ff40f489ad0726456409e81c5136e52ec0a390c90f0a1cf486181c703d6063c0598107031a26ac142919313710a1624293472b86013c3ee418d91f2063414241c58f5e071494041e9937e057405785a9127e27148f288c3101a231445882150ac205042889127136244343ab81ab246a58acb3e89af059a0d4c0ad93c300d659ac1dc852528d226ec22f92c723710576057893f137e08542b0811f0452270476588c3101a05744e281e9135a050489389b1221a40ccb3e41e9937e047c4e087b901fa24fc10a85610726516409f81592242162405689b503d2062c6428ca91bd214449e187932a5105764df811f13821ee42c989b702ba26b420d81e919ca0cdc686415d9a1a0d3419b83fe815f24fc2b089bd0b4a02bc0ae8924883704fca5480ad094105764df811f13821ee40c9851119e6231446088c3119a22c445a880d10de057491189bb015a106c250cd0d045204d437781808837047c4e089b3041a46345618d7f30be5b2c4d8423f8dbe) (ReplayFast.packedGroup 6 0x414c03e45059a4633dcc158cea840f0a34103434392ee0d1c1a144cb8d1a3fb2253c5ed0d8e1b2c9d54469ae2e3842232cd931f2611547c444058026003c03e40d3807a034a1f7cd4719f50f3e181835c879b491429643c7902236da1bfc4bf1a790cfe2a1963f002e1102194cfd71a890c8669581771bcd09f6822823a84c31bdc1a087208443087c62b91731e8d07de077822b178640440198e6c836f1484b1b41a78e9642f20d2c077077101e69998078830f25fc2b1897c81ef1a040e880d481b33dc4744938f1a5502968b2815080ef01dc0c380a501b25c9c06c80a501ee0aaa0c3c0a5030e55cc76e86e6830f0294558413786322d1a052c137014a03de03b80f7214d0296052813700ee1f3406c85cd215634a454181f6814b029409b80771962492a052c13702ae02948d580a5136a084caa986b7159a4eba0b2d3af2aa504de03b87cd014a19dc33a816508d6061c48089b5026e51aa0c3c0770f9a19dc33a90a7026f1adc09b41658d6e01dcae786750cee1f3409bc7331de5029603b80750a4e02944f683cc814b01dc03a80a501ef32c447840a580ee03dc052818723bd02960fa807700ea149c1ad80f70f9a02940b2860101b21adc15083b104ae41fc09b40a582ca180403b80a5189a27b49c340a58c9e059403b80750c02149c06c87cd034a0d741ad97a9036e492c0d389ed014a1f820d3c60107a2314c00781a718e106de327860108d60ca49f98e80834b01dc06c88f1053644e4425418780ee01d40b2846b196103de06c807702ca559c23586b080ef036403b8187036e05940d282ab01ee09842878680836f036403f818700ee036415282912cd6350c2658e1c830f01dc06c81b702ae0a941108165030e33f468380371db243c2110c0d900fe06de03b80d9036e17fc15286812f9e3c0494b877903a207f406a8a830aba26dc2bf8da4836f01dc06c82ab04fa26d403b89c101b21974110931308d206da110c27d136a01dc4e080d90cba08842358465036f0a94109900707a606da110c3bb04fa26d411080770642077c149921503ba0674ac180d91456129c4ba432180ee036419091fd287a5ffcaa9432189ee270432e860108c258445608587123e254c803821f1b5e250213ec22109ee01dc06c865d02ca0f1c207846b08de0aac15283bb251a58a42c38429158108860c38221136a407ca7242218cba036403b89c107a606dc0c3827d08c201dc06c917e830f01dc06c865d02ca0f1c0d2846b08de0a94803818707a627040dbc925137e26e43dc8e8a830f036403b816505560eec300841d054a3b6489882ab030e43c459390fb0a09061ea498d9f03a2473c36b8e3e826f1e9c39697c10536101207ac6b90c3e2614ba2407781ea2cec35380d9026e01dc0ab81b7030e05944db840f011e3e3c6a08e5916de3eda0c3c4f7066e0c840478929141227ec0c3822128ae27c41a989c2864313dc16d83371a8239647db95470bee208c3ed829d2c6a47f4bde8f30853b3edc404829c836f01dc0ab813705b603d459d86a701b211240db8d411cb23edcaa385f71052208c43c87db272e3dbcb3583f9081e0a765d88f8e836f01dc0db85330cee03d40b2885d08de077c64a41b780ee13dc09b833706a6083203bc137066e01dc1a9820d026e01dc93c871305b603d459d86a7036e26dc0478d411cb23edc2068e0a836f144c14e4077826e0c1407a80d9036e01fc03b95e92b6a25620dbc5ff0d6e1ae406c81b7083a2b3477941b7a56259ac69f413781ea1adc35c80d9026e01fc19081b725623ec469f808f067e1d4a0dbc6b70d72303c1e781b686431ccc29981378d6e1ae4190813702ca18046078c228643059435b86b901b233fc48095e91db200dca91829b07761ddc1bf89ad25121ef209bc1650c0203d435b86b9083a36cc33b866d1c521ec44db8ae3011e2ccc7d840f581b21adc07a935f02ca01fcb3593cb053a34fa07ac7790d4e036419b8137064201fc1f786750c0214c41a980f5136a0824aa945318a7215f21f7c0d9064204dc3bc86b90d4e14c41f7846b00fe158419b80af01ea3adc29cd46b09ee083207ac35301e90fbe55a8abf1d021a0c381864d165a0fba298c321026e1ae4298872b1d0114c62358503842626d2190c1370ef21ae40b281990c0211ac1948e810c961c0c28141378ef21ae409b832102ca0664300846b06523a04325870f0a071b345c94321a5e2036403f81370ef215841908503069a0562281c33706ba3adca3595530a625fb46c043218d7204dc1908c8f06322cec06c82e50a060a8460785ff21f1140e03f834d148e249c56c8d94826f1de429c81370c960ca40b2850328d62802281c779026e192c19481650a650ca63009146826f1ae460787790f4e270c29e8329026e05940cc846b0b52140c2964137a5e2084c09b453d86b60a6c35c985b167614e41ea835905b61a9c06c949b1a7e3ecc72b8e952cd215b229cc0d902ae01fc8f080768a27059433b850f90ba1426235846f12b113d6031815089e332b48fc837881b3047c4c18073026a036480b84f106b60c8408f8723156113c608f80d909973c0474e40d980e604d415080ed1202047c265822312e21a043d280d920aa031c1aa44cb80e604d4343811f066e197426594d5138227dc4d944cb80e61e3c3ce8135054203b4480811f184e))) (q (ReplayFast.packedGroup 6 0x144695802100123dcc0018ead04fe2924144829b01b2050c7f388210eb25512028c00918c21a9c0018ead00a2436c0468ded261a1c9c3e7856280a301ac0048c61023e000c75680b704fe2924144828d04e260bc14d8e891386014401882752eea286c78291c111e501467b8861300123dcc2a18e3d1b16228ca9e89b3124a2bac41080511fce08f4b8d40b78d4e00240018ead2cc20a843e786bb1bda02360048f731ec618fc2a18e3d1b1641ccb2940099ee201dc78280090e3a3db40ab808d00ee3c140018ead016e039c4108fe702de09fc14480d882df260c03b928705420a9400987cf0665002600489c281cf3dc42a18e3d00ee3c140018ead1306214c5f582392a8e379c45188d31a5502de2a18e3d05d23cca046c7970f161e5400487231bc900267b885431c7a000c75688530e260234004876d1e021b1c2ff86a705765e5c451860b0c5e2374415870b047102363ce8deb0d6e37b461380a90bfe11d43bc94928013000c756864f13060024b7c95690f4d00260018ead0c9e01dc2ff8711196a144a001cf3300063dcc03b8f050a8638f41748f7110a630b441088231ff61f6c0048d8b011a36742ed80b701ce1a9c35b86b90c5e303c389982881cf000c7b985431c7a00246c5808d016e01dc78282e91ee230b44108ffb1b3a18e43228f63114620a43fa85ff0cf64c742248c511edd02de2a18e3d00ee3c141748f71185a209c431875b0ef20e640df8f6e811b00246c585431c7a02240018f7300ee3c141748f71185a20a43fa835f06c23b6c9c08de72caa11244ac8cb123ee3db2004cf7100063dcc2ff85431c7a01dc0048d2b011a1db48c5864b0d8e1a9c0a185ef16de187c7ae408d8006150c71e8f7300ee3c1417480091ee230b44108ffb0bfe0994190803907ae3d547b1929327061522004c0031ee6150c71e80771e0a0ba47b88c2d104221f47fd810f00621eec7b1938321aa3b6c1af93811bce00240468f6f016e112499685350a6e1b547b540b783a217fc03b8681157e06245b396f10f42492cbd38a9f154502360018f730a8638f408780771e0a0ba47b88c2d10423fec3dd8f6327063b6c86a835f2702379c00481d1117e09fc132847102de2afc7b591ad215d002649f8d29037a3dba001c5431c7a190405b80e7001234ac799808d021e05d478282e91ee230b411988211ff609b486a800301063d8ca328f6f0ec240c41cc8449035e54220bac0091a5602349c980e6811b02dc2a18e3d0bf6362c45193011ff6208411b40099e66150c71e80b7004217ec11d8f05046e20847fd90d502ea1904134868d04da02340418007104e218c4238fe70fae039c0f28d8b007231cc174839700123b6c09482bd057e17741298e8910860a1ca57908b1aa23d7215fc5431c7a00842fd823710423f9c01c881b1ee233bc3088e89295e3d7215ec30b1fa90026174826d011a00240038269185e0af415f830f0d820a0e25282868477039c18280e703ca362c79980630072150c71e8021016e19042fd8f71258220847fd8fe704d209fc2ae8e8916d60c2c7ea8edb0bbe3f947b541e58a8638f405b93011ff620849608f7082eb150c71e802101ce02dc32085fb046e1324b71882108923fec980826d1b16020c31491b31e661d847b740e781ce05d41908f0482eb379c7b880e71a56150c71e92c1016e19044108ffb04da001c0bc8f6d04d209fc0489301104a239419b85fb18e61ccc4e181750426189c9b993f9249e198c7448283102d05d648c816d0b65039e6f380e7016e150c71e802b0bf63ccc177823b10423fec9808d8b00621904134826d000e43547f387d7066e3dc49bd8e890506184c677924f02ea06c602e807c82eb1bec7b885431c7a00ac6398f5d0a7e084c46b904f03ca1ecc8fd8895112e214425486c124cd039e2a18e3d1bce00ac05b86410bf63c14176823b10423fec980826d21aa362c0038f631ee23ccc0878de701ce06bc0de88f5169d039e2a18e3d1bce00ac176823b104e218c4108fe7072a05d419e8cef1d1102de0d8835f0a8638f42fd93810d963dc46f3802b016e3c1417c937105ae0b4c7448011002a0c2c11b88211fce2dac03e8d2a816f06c41af93811bce3dc405b8d8b01ce0d9c25e816f1edd0d9e0d8835f270202dc6c583371ed63d6c0bad37b064105be6f385431c7a591c41187db10423f9c25c8f6d0642043c9bd85531d120fe420997090682233a073c5431c7a02dc6c581b11e660d9c1b4835f2702379c7b89647104a2394410887d1ff60bb4015864118e611244f294910f5a1aa43b08f6f08ce3d8c45f932d1abe14d407386d51ed6127c0ba816f249e183c2d841b19db60d8479940b78a8638f404481b11e0a54f44138863015a0d7c2fd8f3306c20ba44b38edb2702379c45980b7305603f43108563075e5bc41cd86611381158e6c08f3283630224056835f0a8638f42fd8c73066e3ccc1b08edb05f24e0480193431bce3dac008801505de02dcc1581b112ca16fc07e862108924a0a2aec139066e3dc42a18e3d27f210a47ae91bb0e85150e2a1855d17de34aa2aecbf302ee3c122a4d3811db5150e8a58de68a7f3d747b88213111914f68ba927322a1126612b82c9093114e62bc945515210b4698f96a105a1123e78085ff091d06ee0dd8d408a63133c85d45138c9e561c9c3450f8066) (q (ReplayFast.packedGroup 6 0x18fc04588212ca60bec43e87ad0202070cae142738b52169c5f29053179e4aea129c04108da56740ea85e50b52169c8a292bb03ee2fa4829878b301a622a0aac14f0be64d7c1fc80410c0a452499484c1220611240aa8253083a1844688861500aa0a1c09582731f2e36647718e4f0d8635cc410882310361f6c32f8bb084e71d6c13a8d6f04e6386a095d149008204ac364917d17c90a1e16d939a84eb18fc30885f304ea358c6d0935d19a909d631f86110be61d6c1398e571caa13443618c09103617841c587ef10fe0f7499542738c22009c1544253a29211240208605220613049948f3f1a663e246c98ee11a22392401382e3266e02f41c5858d0bbe4b6c7c54155a2921124020860522061304994814f0be610446918d1519d634e48a58d03004e0b8c99b80bd071616342ef92db1a79053e9af8fbb029e05542088d42829f4d7c7dd80410c0a452499484c122063d3c6d38eeb1f3a00740a7823da296396a0a7c4490bf6053a0aac1551a222f220aad14908920104302910309824ca47a78f9d1b4e3bac72d85fb004e053e1719337017a0e2c2c685df25b63eb208bc0030476010420a840f029e09cc30291492652440c22481551f3a369c6a18f910116013c08b83071cb617ec11e4117a2921124944811710750556001914908920104302910309824ca411d8287029e103c20a85f302aa34cc7c48d931dc20074129914b1c91094e99b81af07162f942ef8f8a82ab000c11d814f0be601043029103265209cc20a875b07f218440aa8ceb1a7218fc13a83071a062af4013825282ab1844001823b029e17cc020860522064ca43ad83f902aa008400e8d631b320c1c31f827482ab000c11d814f0082181488184c104e60fe409c81551dc60aec8a58e4e857717ccaa38eb5283a1d0c410882306821f5c3ed82df09ad055630880030476053c2f993290c0a09cc3ad83f90c7e055413a83071ac60aa6a0e8253a53a1c4c35e86e482ab000c11d814f0c7e18442f991490892010426082730eb60fe412981550552452c711830504e905561d08bd5183630240aa8cae8553000c11d814f0be618fc15d914908920a1c27b856102720aa215dc6110e2e2cdc80088d50df2206a154c63f01161e24240875f0eba113445384cc850f09cc0a7840f082a1d6c1fc8d231e9e3cfc30885f3008218148a49329220611246c18f430c7e09d418382531c6109d630286e90dda1c4c35e925884e7053c207875b07f2010416d92e9038e09cc7a78f3f1e923b542f986110d86181437491030e2621c47a142738eb61d7c1c7838900820b6c0e3840f0272181460b86e9055e054464396af0a4e23dc968890315ce2bd457b833b1741053e9af875b1ea2053c16d81c71dda0b7460b8f22829f053c136c4492291053e9af8041029e09a6c338f9e829f103c9af8f93082a35147dd875b008209a42f885f722a6567472e8da9059a053c7764269881e4d7c7c984151a8a0104134813b02fa39741298da884d3103c9af8f93082a35147dd804108da36a41298e5d029e09cc776414f81160074027814f035e165499587ef0fae2aac97785311f5d053e0458be5029e3ebc1c58aab0671053e5f2814f1f5e045c36187de84a7013c11ed1e9266e045c816423ba256000a119c10f11a5079602d8067083906262f98e5c82eb10441dc416f8e260d7206cc09d01b104de1778f4e81cf0bbc69140d99bda0a8494783bd0f4d02de05b83191a6201dc09b86bb02220aa205bc31907760ef45a3408d8f5257c2028c2a100931f3c1c14009806e2222001c0091ee6150c71e80491b1654f441487f510423f9c02889c110a63dc40018ead1e6602346f388b30da63d8cb308f0f21b609fc744835f19b61afc00386612ca902360048f730a8638f40248d8b2a7a208443e88a3016e3c140468edb01b23d8c23b90730c7e15d404586d3085e40c48248f6e81b300247b985431c7a01246c5953d10423f9c7b880031d5a5984787827f1d12184c81f408d811a0bfc4d640b7860a26b4046c0091ee6150c71e80491b1654f44108fe71ee2000c7568f3305d20bbc1718f051bce3b6c9c083710d963f6c9bf830b06363a245b58cef1a56011c41b91108093012479982db0a8638f417482ef1e0a13d46f3404980063ab47b885431c7a0364695954710423f9c04686590a8638f40048f731e66036469580211ec601245a88f6e80933ccc0048f731ec618fc073844902de03640248f6d083e51ac51c86df290101260018ead1bda03642a18e3d1ee234acaa388211fce023432b87750f4e00247b980b71ec618fc0738661089217a45e28de70092459406a94bf01fa124c75a976b1eb901260018ead1bda03642a18e3d1ee234acaa388211fce023432b8cb50de200247b98021016e1aa435593d11ed60474024817501fa3ad429684e11eb905d62a18e3d1ee2551c413886318e603540d7862107323b6c1b183650b9d05be0048f7300a24ef2073c5431c7a00247b980d91ee234acaa388211fce023441288e500063ab46f688530cd21d6c32b8ab31dfe32d41dc408d80063ab45cc900b011903660018ead013a0024087803104ea4ee446981af1bce3ccc06c8473039a074c5c68ed9003103662a18e3d00123dcc42980031d5a119c86d8f6f06be1d8435f40b780a22702046c27f01b1014605b85431c7a) (ReplayFast.packedGroup 6 0x3c45ad90c111e246448c480771e4e58d47478323069a321c784952a825b018c86040f1840607f40a782270fa238149b590c100c603c409696f52c3652548448dab0b8e44d41ac861b1c7503c60a791912c6a430403180770fa246240d982a501e203e4220952a8367430403b87d100c20664ae691010d75066629083a8829f4dac15081c3081e56f40a780ed2b460a3c155835d0285053e113819901c62d6c0d981d50936053a0d9c2270332082c07181b31712070c2079515054245949b581e504de166c2e485910556329c19580771d021e9c0a190cb2c1a528419284f08387089c0cc80e303665454150936b07e212bc23f8ec901f22ddc2f18e6d0556487c3fb41b383320a84113936b0a42148c271820b2b460d740e141998542089c0ce81cb033e07240f281c70a460664a08835b05ee38bc12a9446833306740cf8227039607240f281c70a4606cc0cc4221a77e3bda0f2c26f029d071e150847f21b637ac13d85e92ac90666113936b0a42138c0e181990415070e15080ed01f20aac90f83ca8333089c0e585b9033106ce150822726d6568c29784e304163c9c0e4819998f6053e8ef82aa822f01bc11040bda6be180403b804122921c949b2914b2b92045c05e8415081e053c6d9871312de1ca43978d050db2484c0cb885f2eca620c12481b3033209641504199b076218208bd149012b19dc0398077022d016602c807700e6452404a8677022f0ad47b24095a6be045c05e405980b20c1c121405980b2348c7188021033202547a78f5107f204e40e191f110823d2c3029149073a103c2248ed51f9a3cfc818863f0575070e02c8d230042176c136903083333d447a785f300b2348c1fc8139066e0c0471881991e96103c3a18f3e833338c41fc80591a463d4404a8f4f00424b0441187db0256066428b91f08333188c4e1412b8be640342644095938a3d3c38980591a460fe4020812b1c62008404a841d03322e7c741909b0c3e0794b6d809683333d2c0bf8ef4812b016420780948257182436f8244812b1c4c90e404b84760fe4001875b012a1054207804b1a463d3c79f81171ea21814095871322964872095c61117f24c8c3748ed51e920b6c18283071dea38c4010954505022d3208bcf4f081e3cfc30884151a460fe40a780771e9e1c4c8a58e3111162d32025c00304760254025812b022e0104992885f2b92180439985270a4a1c4c20784150eb61c948a587290e5e484c1248197191e36ccc2e975f2e0e06640d9d6f105364f3a0ccc75b0366251c8c78198836739440ccc75b10c1045e025809502561ccc11d85270a4a1c4c001840f082a13dc3ad83f902724a7c30291492426045c0e38151120623dc1db8381127a1ebca94411785b60bfc1839295022e3eec6a292a31f2504ae3ad812b02ab0c14374412b8006025411d804b21a2103c20a875b07f204ac0a7c6010dca0f64558412b8eb64a7c94a860517f24c8c17481171f7635147c98eed1f5e008430c41178ec246d47748fab06820b7a04ac04b0eb608ec0018117012a04ac3b08fb102aa1ba41828307253e053c38e8fb682ab012c001823b022e025409587611f6218143ad87132296053c18286ed0d965d244d6414fa53e1d8494a85fb2e86208c3ed817f1a8210447db8c311f1d04ae095958d1e9a18143ad814f060a4ba437686c7087a4cec64a414f80b20ee2095c0590eb61ba418283b8822f1d6c05ec1990c0201048a4872526ca02f436386c5197625aa05ec07500ee60a486c80bd0aae045c21e8dc4822f01dc28940bda5b6484cb159265307a31c4bb440958eb601047a88fb50c0a02f418282ff022e1b9404a92db2c562f9447b8d80812b3ed404a8fb8822f3ee47da86c9012902f67dc92e9012b12d47d7404b8476000c08b804b22964d7c020826926be39747a8814f0eb6010421080951d8602f46d4846d03aa09cc06a40bd8bee4d7c9a888211ff613049c18eec812b10840a7935f1cba17dc7a8875b012a36a401391490982112477693370716177c0958fae812b010423681d5013a09cc8d9404b800608ec08b814f0eb6010409c85f302aa094c30291490982440c224914b0386012c6cc8d631ade008496082e310423fec42380951ada04ac6d086c305824a74185860b0c2602f46b5404b8272053c2f981550eb6094c020860522064524224935f038613041fc804b1c9e3b8c13c82e3260620844118eb9108e1f6c0958f970d860b0418581b32e6218c20d9c60b0c263a4405ec1e504c5012e0aa801d0272053c2f9875b00d6107412980410c0a440c8a4844926be070c26084e507f202f470d81b304ea04040254275811618fc332829511c20e4c1c5884710fa048cae18e550a6a4b6a0d9c08b003a04843f787f110fa1f9cae180710a6a013496d96ab1c25012e70d808b003a452422481b326561fbc43e804b2b8614d429d92db1ca906ce70d875f0eba45242248041035e0e4c1c581b3111e21340918be51ca9048e09182c283671aa45ea808b0c7e17ccae1842d0a6a311c96d88971caa12a43078c08809703fc5ea808b003a21f4ae1842d0a6a311c96d889b1caa12cc0258aaa817b022c31f801d089217cc2b08279266e594c17d882107260e2c1c881b310fa02f4ae1842d214e311c51b8893060a22dc87185df1dce05fc76741c39b0638c47a1953d266e))))) (q (q (q (ReplayFast.packedGroup 6 0x5566758bf31aee05dc8a58d5681bb03746bb815519d605e46ab8ff102aa33ac03b8d63017a0f048e684b7122641cc15c8da082ab02f427b83c108a60154af684c51aad03760bd8d57229605fc675817b1aae02f41e088a31ac600cc5288da71ad6101cab684b705b64b8c6d040bd9b16434405e8d8b014a355c06e8da325d60a0205ec0a51aae03746d180bd00ee055205ec3f91b4e358c6c58605014a355c13180dd1b4602f43ad81e11ade0b9c25c8da126461c4ca0e8d9308220a020f0c75b1b1602946ab80dd1b461b2cb2d82f902ab05ec6bb40bd9b52358c6d385f71b1602946ab80dd1b46360c1778235104a239425c84c31b4236942838d990c7e19a422496510501029606e8da31b1608ec0258041017a360c1fc8da90c0a452439284491ade452c6b185fb05c608d441288e50cd259342ed863f1ada36640548da7157a1c4c38e8d77060a055405281e1197903766c580dd1b4e08ec2078d930c22105467580bd1b520fe46c181390c0a1c946b781951aee0b7414382ad0dd21b9418386bd1ac6008494e82ba855b369c2078d930c22105467583f90e262d348a58d62850f03746c18d8b0e4a35bc11d840f032a35dc16e91491b4e364c308841519d602f44f68649050e14b436f8150850f36a41fc84cf25da05444438307105633546b141958c0a0104182873302a20abc37496af2e9903766c58d570c0a4b846d38ceb032a358c1438d93009e05dc6bb93e51ade0b9c06e4287832a358c6c58d5725c233ac6d38605061a103cb1a801115ba36841438d7727ca35bc17380dd009a12f46b58da508be5d12143cd571b164b840bb8cea832b362c6ab92e119d60a1c5fd8d8a82e7105443295ea81bb362c131905110461f6c41288e5104e218c41087d70bee01ac5c3860502ee35dc03b873327ca36a46b782ad120e05040b9816d01ba36849918d830eb61afc095839b06c60d8480485ad15d603846b58b7521ee364a06ec847170e048c555819501ba16b2156c60527ca35bc03b8da90bee098c1fc859d23b60f24008844915ba368425e86c31b4a117c6cc903b0c4a4a72143c1771aed0a060bc8cea84eb03d4340426997523682131c1391592007c6888cea84b30e9426e40f581ea01dc13485ff04b2561c337960b04c50966134807704b209a413a86770bfe03d4b0542758d721adc6f24263823e098c134c15704d20fe415680f5042509a603b8269077226d413a89b72696023c6588c931e3d09a607a8419136903d607a828704d201dc14082750826103c55a8abf0286019c1b69828850301dc07a95b30502050c156d6210c02584428442a9807e054207ac26902ae0ab434b80f5055a1ae403b81432c42118415442ad8d7201dc134840f02860f8c34b8e87130a106a140c15704d30a04134827500ee0a1c55f82ad07ee01741dc42ad8bfe09a413a86b9050e01dc341864d055358540fa83bf08350a1e35b8acc850309a41f382810d6e19ca140c26904ea2ad403b8ddb305109e69d284071b46355c29784bf09b6368213ac6b90d6e303c337827504f201dc0a1818d0826561c33b982884f309d40c686b90cde19d430f8f670d8e17ba13ac46f08d602f44ac4273823e5bc487d4269823e098e03b92ae84b74e8c9a94259823e4aba12bd1092e6d0956b308ec084a75b1c9d942439ac6397422e8e58844320c472b41eb9f264fe474d41e580aa610c73696850882520c55941cf88be141c881800d001e5b6c12d95711e521ffa0e5c05507f203f4a908d0327ee384a0e3cec308b635b20e1c5f90bea3eea0d9d07313f641cc0e18b050366084c08f81c70396392c5568b11217241840779005160e2c243438518839706cc0e19073038e084c07e81cb28d6391c5d293392e662a6c5788ab70a360b6c57941cb838641cc27b9876838f000c10990732ab63dd499c81c6838706cc1099073038639b4637966d26722c4c72281c781fa388c6bb90271e2d070e1158213038e070c10990b9023e392c5068f20838f08acaab8b131091070eb368adf198631ea0d9c9012aa5053e288853881e35464357409989be082c09985ed2ee901ee7e180618c56270a01fd36b007e088c03082a120aa03b40e14061807e06cc0fe820300c2042c0778dab2f625b5c37491c306d900fe01f8063039e01ec04c8e2501e20aac092d6d711ee1ba2078d36b2de2071c150403fa6d60494155842901e2053c0a18fdd0542095c01f81c71e4e1a6427b81cb0a5a079423e867509a507966bf8a65289d078e31082ff0dd1072e12b8699161a092452485ff2ee5071e1478143029f0104186412588525bc40d984292dae03c4152828f2b460a2c8cc81e303f101ee0d982a126d6070c01f82ab0d3201ec09284e1041606840ce8bb901e214cc5cd8127219a07ac47686371c5e1e6a092c4db041606840ce8bb91e4e4dac207852507d20f840a18e2f12ea3f743cd8fff15d2165c110407b84160674078936b0a56103c0a18fdd00ce38bc3cd87310a5900fe07884e30a564daca0c82ab09c6049415080f1081e050c89a807b2dde00fcbf5852d055a292203dd36b28320aac078807b029d070e0e781c900722d6c071820b0032126c5bb84e3018a027c1d8847f02fa52820d9c22501e206cc3e587c5029e082c0ce86e92f0a38ba0d9c4291671053e271852c81e3089c0a787d1025a) (q (ReplayFast.packedGroup 6 0x5cc0cccd450042050c00f80030bee08c407a86a719422dbc4118f930fb6103cb27823b1d3609a46fe41438bee03d43538fb5028600540f08107004e35142068ca116de07ac411414381ea3ed40cc8d45081a007c0018c610d4e050c7918201138618d4524808d11aa03643028fc91dda3fec7618f5127063e7a100c0f51f6a000c38993292b9e526a0ccc0f51f6a007c0018c6102863c8c07a8c6103ce0b5444180be82870cdc38e8c991385007e07a8c61003e0cdc0a18c9911763ed20a1c231003e080419b8005078206640a1805d08262d4a0ccc00501ea06641fc840b1f9635120ccc2310332080200fc005046203d43538f23053609e4140801f1f264dec5b78d448537001401780f50d4e3ed4203829b1d3615b416d84c509ea37f214dc00526f603d47da840707820a1e20f89b4850303d47918e5d04f20a0400f427987f2102c2298d44803f03d474d8005005e1a9cc04856d08920b6c41c84f51a8a007c6fe420181ea3e4c1e08e5d042606243538bb111ba20aca88419981ea39740028e5300ce0a0413c8413033208046fe803917522f147aa8fb9113e192421e420181ea0802140ce8701ea13dc9fc8ce3041909a607a81891cba04e435382691f262ec40bb88dd1e4620ac4a782e52a8d09a627b80f5081e3a1cad982792b9a3cc2131c3f9081660b4001401f81ea007c35382630ad9097e1e0810701ea1a9c7918dd5009604aa12ec449020e0374353813902ee125c711963516de3c420e3c0150d4e54f441187db0bf618c42ed965308ba001408380030256012c0e384490d4e18d438986310c162ec4b27810703c203d4630817904d23e34a1a8465053a097c12e87870a0e004c18c98571e5214b2134d3f92c6a3a52095c0152a7a208c3ed882511ca20843eb85fb004e04ac33386631a8611242b884510bb6190402783db2d663b020e3c0152a7a208c3ed85fb020e07843538cf71bf62dbcb278df327f2370a002c3c1020e07843538015000a116cb2987910c7e19047bb966128910016002810701ea3eec6fe8d45081609a40e3826385de3d420e3cdfd0782005468988af098a112483d8913095a3ed2002c5fd0782041c0f080f50d4e00541318143090a1e447dd8f2304d209e420f8ba91f5e4d44a908821104641ec7fd87db2cc218c40e385db1b3a0d7c7a89381000a3bb2134c269002909e607a8e872b6657cc9f042638782041c0f0801504c60fe4251946a84c703d4353826304d317f407a86a726a21e444118fbb16c23e4a131c5fd07a64d443c888231f7607aeb4981ea84ab03d43538dfd206e371a0c4c5f70311041e08383f92fb5057631f864104aa3e72083c0dd03c203d4353801502ba098c1e08e6b144a116c609951110461f6c083426382ba595c001415d81ba078400a815d01ea1a9c131802904d2548472e8b230bb63242134d5211cb5098e07a86a70006098c72d8fbb2ca618fcb308f9c84c7098c2fb80271942209441188e50fb6593c31885db0c1619948d68e9a84c739742f9826311c61f6c5d881e71c91098e72e903b04b7598472741e38be6000c11d804b0822199c82c8e4882bb03740f080f50d4e00540f180271cb6057470b41e383c6385c7618ec10bee32845b1965283c7057472d84d51f7505760ae8e5d230a182c30991ad1c2505762fb9351104a208c47287db206e041e5d8964f03d503760f080f5023e1a9c00a81e3020e344400180290386116c06e909310ee239481b87811a22000c59185db19223b0206ecd11023e0fe406e410797e607840838bf301ea4fac0f0823521820ee40ae8532846b078415041e397e607848688bef000603d47dd935b196e35120f0c0f502f70a6c0bd8ce322bd05ee07a8a4882ab48cc7e240dda806084a00ac0dd2296005206ecd57002a0374675817717e635da06ecbef002b005405e83c11ac6228c2fe80dd1aee0d1c11c882910f2145c6d1817b274a11240478da502aa10140ab8da920e605fc178963f067e12b49cf8ed90ca2584a0bfc0331101055605e80151ac617f41e088a301ba35dc1a382390a2e368c41088471fce0d043898ceb02ee355c6d38b6b1ad6055420c8ba91b420b046b782ff30e905ee05e83c1287a02f41e180151ac617f41e088a301ba35dc1a38239105221e428b8da304264dac0bf41559b4e005406e8d77068e02f46b18ceb02ee355c2fe83c1114608e441088470fae0d0438985330a5e133c9778d932e2a56cc6d08e6d058235bc0f182ff02a1037603b8da91ac6005405e83c101ba33ac6d3943d2582548491685170892244c8398d931b4612b421482f081bb358c22980551db20fe403b8da9002a02f406e85171b45037603b83c10852548448990732c7e0bc200ac0dd1b4605ec0aa8bef1aee03746d181551b4e358c05e801500fa00440198d5705da12fc1598da115ba364a00ac0bd0782228c6b18da7002a016c02e821304b60b6c17692391aad05fe2098da7017a355c13c84c7097e1cbc6d28da12662136c5308cc082ab03746d18ceb02aa05fc6bb81771aae369c6b18d77017a360c17482b31b2607846d284bb04d107866d380bd078250f46758d631aee360c174897310461f6c31a86a7004655b46b582b31b26019c9a9860b0d4a1124631907313861ca4397836d1dfa122c244975f196a321c5f1417f81ba368c0bdc7331385) (ReplayFast.packedGroup 6 0x1d7439986e9138658bc02189ae800b0784002400b8782012c4e240058016007c3538051020e001400180270476012c1fc812a804f002c0288015000a03d405d818926a2208c3ed8003020e007c353806f0892009c67b8b6f1be658d46fb840d2b8a071c12f402780a2005400f806f08ba112435380f501760624005800526a22094472895d10461f6c4108ffb0006009c08380b7099201249808ff307421d040368d391a82141c69e811d2c920394b1083f92c9e18c431a860d0c1e1eac141406d80de01b41fc805100de002c0029659000501b60058051000a000c036801e809311240058051000a000c0248107003e1a9c6878b6f1d6658d475e840d00d902de02880150016001407a80bb03124d4441187db00061a9c2ed863107f25962037c00b00a2005400280f501760624024935110461f6c41288e510521fd40018107003e1a9cb298255206e02dc2ed8d0f0c622dbc2068eb31d7a58d422f8ebf00de245a046c03107f255841094051819e014404680030092002c00f811f0d4e5444412882311ca1f6c5d58acf01a211245b484c5097e03747c48f9915ba3e5a06ec08d0006002ca88811f01ea014406786a7003e20944728bab0092034422b8101005e11245b480dd0c8213243ad88230fb618d43898ab3013e110c3d195cd0f9e03ea080c3c3000503ee00180ad098a12fc07d8d391a7a58fc6a040fb82ee03ea06ec0031d723afcb1f84bf1d750346a88882511ca548432d9448819f02b4035808d00061a9c005951110461f6c56780f5023e0a8449289ab0f9e040c82687f92d4e26e2028c08d00060124005801f023e1a9ca88882511ca014406895210cb60fe4a2480cf1b8d034600180f5023e112422b831d2bce37e2028c08d00061a9c00f800b2a2220944728bab009203d408f80d1089245140288df481a3000c0059511104a239400f80f50176062408f86a72a4202dc32d944908ce1ad205bd03b0cb63ae2046c6052652047c0f780ad003e03d405d81891ca60a8449289ab0f9e23c406f86bb209a26fc34391171372087c8ae86bd0d92471c3fc87fd01a2190484588c7137a23e42b392bd1775014604f8fef0f45012607a8049013a0142024c00b003e03d405d81890d4e0054083800500064d44412882311ca1f6c4ae8049025618c402585db0cca59846fa8d3900db071c12e4049acc2002c00283f904761a9c07a80bb0312007c00a9351104a23944ae8003020e37d469c804916de3e24b1a84491e8606e403792fe8093219c7cc400b8016005405d81071a06007400f80f50d4e01b4512804880db02ec718800b002a02dc6dc81b901ea041c681801d03c2007c0c486a7000601b451f840d1cae58d422487b7052a021e12d8e1680db02ec00580b71b72041c68181eb000602ec718800b002a02dc6dc81b901ea041c681801d03c22f5400f81890d4e037446a88db11b21fd4472808d0eb64a543af875d0c0a01b47098613009a2d2c4168179020203fc72b8733063e4c8c3728e1b1caa1af4043881b0c760c4a036c0030c0a4fe40bc8e570e66305c18f9323039e3b940368e4e811b02ec005801501ea078400f81890d4e199c33182431cfe190470b83150c0a02349b340b7817603d400580b708924524c3840b781ea02ec0f0801f03121a9c05b823b00960fe433388e30fb603765d8964f1c924fe470940b78176002c00a81071a06007400f86a70093102c59185db2f0d002e00f80f5017606243538173001636e404880490466385c320814301ba2c8c81b88e104e63fec8ea8ff4809302ec0058db90092112406e91490005012605d8173001636e4681801f01ea06243538049016e199c332804b0bb65dda05bc0f50d4e239c47188790fb64e5c31a80030e260b3c3744049817638c40b9800b1b720244711801f01ea062435382db27d60bfc70d80491c2e190481b88e111c63fec42387db2d6a30ba024c03901ea318408f889d013a012431b88f28123018c7aa400b82e603d405d81890332078c994800300161124b43887711ca024405b8d028123047c83181d3039a15ca005c11f0176078c07a8e531072080405d8d0303324ca4001802d02e602b407a81890d4e384c0268b4b105a4fd4b27862d02b609fc2d988db1dbe598408c800b0122385a100ce3116ce2da460281091c360dec4e58e1683c706640f193290005078e10080bb02e603d40c486a7005a09a4224968710ea1f6c9bd81e284d30f040188173003e02ec07a811f0d4e1ad49e08edf1c2a2c8a100c0bb1a0607ae0bb8e22816f007c07a80bb03121a9c3168e13016e1aec3e782a1051240dc70b40b7817603d4729878f0d32523c05b8e171c360dec4e58e3083c7593c7094199817639640cc84c70005066607a860503321b2488b8764833302ec72c84bd1ca905ce05d83f902e660b4a0f417382e60fe4aef41738176084c51f8e4908024b8472b40dd8782007c05d80f5023e03720a1c01f01761a9c001826d03c5037676f9465073d007e05d80f5003e397205dcc9d01b9007e07a80bb0332050c00f92e1000502ee07a8143003e000c05d92e11a8902ee07a80bb1e46007c1fc823b2fbd02ee0a1801f000603d40b98d45004207ac1fc9407047658d42248201194220a43fa80150e0e01bc05d420181ea007c0f58143000605cc1318d4483d703d40a1801f0006))) (q (ReplayFast.packedGroup 6 0x3ac0878b55174a313c23f410f80aa5aec39b87cb01d6043c08c812f02d23a9c785411980aa20dcb46957d034215448c794d7036504360688107018200b402a811f0a56138c41b8b97277a1d9c7dc40d181a2030402a8107021e015c23b917101ca5aec089810d005a046464f861f2b663f7404b84e3086610c4197908717725e3465a4119821e041c02b847d0182015423b917100ba01f401980e5022600b494d811f202e436c89e80ae81a3043c08380570182226472280fb01ca00b408c80552d765ac40688221002a03f4456411981ca015406096bb0e6e1f2c02b90b901a2617c424410781ca015406096bb00ae043c08f81571c8e5ac4613854d2ae6094a07dc05700d6000c1e1800a818303ec02bc05525d500b60728055005a015c10980c1247e41c408390c110ad015e20280e51e0608acb90955700aa5aec5d2932f2a3a3ca433f8107238500b601680e520e208acb90805500ae041c27d8d651ba9041e08680e50456555cb90805500ae055c0758405021e474463a8f030f92046408e81070e0a2f6cc03891d154200344844107820e3b4a08ec405021e43445b988990bca584ca1141199e061f243ce951d300e1b6437084772a92498a083c30928be32d2016c055247e01ac01640e580d603940054101823e041a072c0e5006a18a403081011e41041e21d86808203040402a8d7f225e0a6485394f32d89040608080e501f6041c14c915e820f18a402a806b2d8a5ed44e192b129b200b207dc06b01f5040631480d100c244bc79040fb8426002a072c0e500aa14cc07d80e584560404072803700aa101461c88f323821e34970866a8203430402a853301f7034402a862900c24ac47d940e580d618a479080610015030602a91d1247d002e068802d21a2340c0608d1b01ca33dc691800b05d2343411f89ac81cb030468d802d21a2340c176813901f6351408f8d2301ca35fc4d686df02324ef207dc07313690396868929b1a1a181444240c1805a434468180c104525ec40c08d2319ee429417789ad069a0d4c4d789c3121626fc99488f0818300b41e080c119ee012c4e28c33060a037609381508183348c01689b30c52434468180771a8a0cdcb798869100a00ac2fd82ef0472208442389ad05f234540608d3d058212e46d640c182721b240a0893f044604ccad7402d818203440168d1b30be0304068802d1ec2346a016c003136a01cc0e180c101a2351431480dd075e08a414c97b10302348c67b80ef114242940168b3d1a06072c11b82ef0cc2209c0a092ce81bb0cdc06080d1136a01cc6a28003023e0d6c1aa949505b60c0c6818d1308924ef41068f07017d030606880c101ba03ec68180e5020e08a41df81010f1a288417e8330820f348c08389b7023326d482d93ae820f037411f8d1a81cb030406e844901ca0406314811f053258bc68683b9135626fc9de84f722cd03ee00180c101ba047c1189521089203ec3408d0d00060394a9040fb8892000c83c832920da151c1848cf72cce0dfa072c0c101ba346c6bf89b5027a52540398d4120da031c05740dd869e0d344e1915f136a26cc28b84fd1a7e036629089ba81830304068c0551369030606880c12462340a068c0d11a06434c5d797010a09034669180d12f6233dc17789ac81a3348c5d98d1a8183348c06880c11a36000c08f82e91a26112406c881d1ccd0366001906d0652031c7e9944119ed030606083191a2a48c44d682e31a050346060800301a2342406c92311a86000c681802f02de2e7a06ccd431a12346c06c8d031ffe00bc17487132ad9036668d914b21a6037467b40d18182000c18580fd0046034474c804d00e21f947f3927b049a182c2eb827f27ee039479080d91cb6452c30390d318f65c04227968f2cc257744af40e581fa01dcb478b3d11d2396a068c023061603f42fa80cf01a201c4a9d80e501f648c470940fb80ee3a6c3c89521002a115c27a8e971b86031ca2040e59cf205dc1dc82a91b8503463f587e710f6208c1e280d11cf203945a28e1281cb39e48a590d31b86037600a94192e0206e4b7b834281b30ba448340d180ee41a459e82371c250306001830b01fa554c6918f4f0046030474180cf984a2daa060d55301824f8c14340c19a46554c9188ef5000638c40bb8ddd01823f341938129019e01cc56a40cf9ea218dc3c8801509362cfa060c11f2d9a11240a886491b661fb205dcf551ef60304712836e816f03f4bc54079821e01e2037c031036101b614497c101b101467ff842521b22f6a021c0312bbe446a00fd28d1371001607a817b01ea00147dd801f1e4201b4021815d000a02ec72d80f51f761a9c5e882e91e9d010e07a80051f76114407a80051f76047c22e84571b4e07bc001401f800a03d47dd8e5305423d3c00f85610ec220fc4e2401f800a3d3c1dd811f1f6e007c02880430b7a350cb35806f135a0d4c1a68aa92f7501be00280bb1cb6047c1778dfb001610a4af6406d800a3edc00f85bd20ea02ba028c7c1003e16f4002811f01ea31847db8ca70d7623fc34a955f2d3e0144a4d8fb3085226b40a28dfa80a35b5c0574049823e03d4653401f803e1f0400280f50d7626fcaaf9165288205446fd401f803e08d2021c11f1876041a00fc01f004f43044df401f8f9e03d435d8687000a3eec19b8f4f137e429c27b89c50ebe) (q (ReplayFast.packedGroup 6 0xee4017803b1a822f1463d800b00fa18a401a8d43007e0184057822b012d00ee017800b008a00b41dc807d000600d45d484bb1a7900be03e80830426022c017803b00fa000c0118045005a0ee401f815105b64df4410884717520bfc7d68b351dd5025e0fb8ade811700bc74c4083805e3a6403e8003004617f407e88e8805f01f400180230bfa00bc022802d077203f420580831066203c746803f00fa000c01185fd008a00b41dc8097023e3d540a8801505b61e4468980b7089204041428c26810701f4001840b004617f4022802d077200ec08f80fd068e55444838d132a761124047803f297a3a5c63190688047025c03e8003007600b407e8d030046507c72d80830182384a041c0831fba4fe401683b9008a00fc7aa815105fe5064726902b049214b2041c0971cb601f44298003005a340c01183b901fa1064724883315de4e72022c08b01060114114802d077201f410994ef00fa000c01d802d02ee12fc69e86c917e20bd426d81fd1e59022e4da80838106112401680450532025c03e8003007603f41fc8073001639140bb93f72216370a041c045053200ec08f808b00e602ec041408b80fa000c04583c31369022e0458373008902ee4b493bc811700b40228299077213dc01d8629023e020c3408101139219244cb873e808b030c01d80450dbe2b0a022c2a101da00b403e8003007618a408f80450cba01cc340844912e24ebc0458219069203c46cb86891842348a045c02d13de25240a094ee808b00ec08f8083277a0a84076809700fa00ec0168d7f30be022c5618705144231ec022847728ea30dc31b83311e1e1b8424c40978076047c04b80c901761a049de8082819300ec40190b50bc6032414c926f25361e34a4f912e8193025c08f80c3013e4ef4061809f0e2600b41dc807d00062f840e180fd1a8a3eec7a8802310664ebc01f8f92818735fc01d40c1819e0d0440740978186030404b844900fa000c01d802d01fa070c0648177229642849fb804f1b8637cc30f93f900be0a644b893af1bb9032604b800a8187047c06086030cfa1934a49807d005a0ee482f842b08e9030668691d1007600b41dc809f1ffe23cc17e96ac812f030468680c100761d6c04b40c180fa0fe40168035018203240618164819303240168229193a4292064c3f900fa00d406083f3001a4c3a063c02d128e554a061c02d0446032c5bd8c7b0b69030603e802d0bc651ac27b905f216a0054a7780c116f64294736982b04521402060c629005a00ec03e85e3216a53bc0bb8d4300c200d482f8241001e047cab9861705c251aa05dc03b1a1a35fc04fc6df2461022e064809e80fb022c016817d021625c4994803d00fa00ec49f8c93013e34348608a84813f030c1508ac330be35fca8583fb2ded022e03e802d18f64edc4ac82cb015d0226aac8c6a810700b416c407d80fa0054088808302162d6c9444083878201f400a823b005a02ea03ec3c104760fe4005807301fa01f47dd914b22921c9472e818908923f3448c800730c901f6041829900f9020e1e0804b012e00ea03ec07d078208ec03980fd01123b04b308f9d1a5e022c041408980fa03f4044826d01070bec11e407d878208ec02580ad07f2002c00e803b01fa17cc03e809f0106025a04fc12108aa18fc90140979afe2b0c36f89c4810700b4114829909424294518407d803a03f40268613019e570418587eb11ba4f6c319403b8076388c03e80731e463c842f983f9005a346c07e88e9013d00ee03e80731e463c842f983f9005a346c07e90d10076000c73c93f7193a513203ec02d077213dc31489b51e425eac030807d1cf24a6c64f8f03041901f601689b500fa388c68d80211e4232844108fe70c5201849c7827f208501f601690d12ab500ee01d824700fa3c8201dc02d21a2556c1dc84f700764a6c20c82a11e623274726403ba1a2000c9178ea3005a0ee468d861f00ce3f7484d93f906da1c1413f90071e42025c06088731ff6031c13580830112005401d83fb21a5031e08f86390c8249c479140c18e0a434408f9397012e11243408bf52912031c1d3409f9cf201f494d8713005a346c07e8e23281e008465085f712323c448f888210c3e176c7fd811f2e1e60dc751407d9cf200b468d811f01fa015c14c8e1d27f2106478890d1281e388a02bcd7f023e27044e1915f1366015c11582190d662e7427b851f0a161a2c33589b5137640d44dc4057823e38744e089c322be0864b79886900fa015c0db84fd137501f6016841f0a2a036202bc2a1005a4ca4726405587f200b4a35803521720154382844b00ae327c30f8f032106426c1b58c0302c647f202bc055023e0fe40168035103a1c142258713217203bcaad830b281a5bdc6bc8c35283205842f185e90c161a7c04f972b0032035c01c941f1c8a53bc5f582ed1042209c7f3885506960ebc0bb82a1202e09fc2a790db049e20bcb6e8a451a1501561fc802d28d614cc1fc802d28d62d7401a83f9217203bc0169843183a556ca35811f1382018402a808f23fa17245f181010f4e11a46974055a1822c4a016c05510ca00b2019d84d196900b606880fb01ca044c01681270dbe20f487589d4805b034408380c100ba01f40198057005a015408f810d01d62e5c41b812f03d103ae072805501825aec39b87cb0542034408380fb00ae) (ReplayFast.packedGroup 6 0x283208ecf3b1d3d046640a8357078d044e270946a82233bb47d78e5d1d8634847a840ef9b3e0a5a026c09100ee03bc03190d30c8d002e005804c8047002c011410f80164842086c00b03fd0236005808c81a7002c069410b8016249a07bc00b01ed041e005814c8203002c49640fd8016255a07dc00b056903ce0058fa481e3002c31040ef8016066a076c00b081103ae0058ca681d3002c54140e78016248a072c00b1435036600594c881af002c2a940d580164aba068c00b2bd9033e00589f28197002c4c340c980162d9a063c00b2665030e0058ed88183002cb0440bd80164f0205dc00b28c902de005966a816b002c5b44097801650fa040c00b0101024600580d4811f002c155408b80160a92043c00b1249020e005893080ff002c499407d801624aa039c00b126901c613e949080cb2efc329930c80af14ac1dc401b9f9e2ce2006c6052c4201c400d85a90a4e17247798bf91566169c4db8feb001e003402b817d158a58d4b15827b00ca07943d19717054901965fc974f03f607f463d849100ca338c1f68d852cf901967798bf90dca1d141488d85124200ce05a801480370014038801b0b921814b1085270dca3fac0078ab302fa452407984452c6a015ca3d84910e8a588c7798227227a2fe429084f7086e0a446c28204803726dc038962107f23fac00d800f00ae04ec0be8605078216845cb80650e261ca43978525065a157c03982db0db25d7c019860b017a34bc9a98e7e80e701943998605229247d44d6813b238900ce2218c55006501960be96352292588c032407182fa45244ac40658c0a4c8c55983cc80af03d4213402d805a01fa02ac1471ba50136153870925e5011e4e189bf0f6a5eea022c4e9077100fe1c28ac6807711cc87a847c805f4594093853280471884942401d80ee03d400582ab054a00743278b49051a008c05c900507a6436cb6e807721820ee427b80f51382197449289bf135e4ae446288c7116223ac8dc86af13765654b0f975f1c39008e03b800b01ea0aac86083b909ee270432e9210803b01dc07a82ab21820ee427b82a5138219748f79210801700ec011803f001608a41a9835103025ec4077987b0c8d002e01f801d007e0a8413f800b005e011c7098045004600b4681803b066e396ca0f840d17060832023c00b005a00fc681803b0e26008c03b80fd1cb606244198e491fba019484b834f0c8d0116005802d1a0603f40268046805f00b401f800b1a0600ec01180770e66396c72b8189081a01141e0802e808f01c43f28fe7271e396a022c015004601dc005803f1cba00b468180fd000661c43b894ce807f2fcc011403b804600b40228b3d0fc600fa00ec00b005a340c011801d007501160118077001600b402b8229053204d41de81812f6203bc85280450892023c0be8e5900063b7c7a28f7e808b002c0168d031b72008c03b90a501de05e472b8e31136e03a4bc1893f274e06f40018e451cb209440e5403f879e008a01dc01501220f5201ac63f0c82021a005c03f05b603f402a83f9001600ec2fd8907008e011414c803500460cdc02b89b3292a08344df80bf122a3c1c2768c9480ab26d4022829900460cdc314805713665bcc43688c9183226fc39996b6808b008c02281350541011601f82db0076008c19b862901fa0fe402283d327f2002caa58e990d560a841a9818113860f8426c89ba808b00d40858023005a107420c836f01964e9c0c082a0807f011401a803f0462008c02a83190c8d01560168fdd06b20d54399841d026901160228e99005a350c0268035007e37ec11883d5007617ec01183370c5203f402a82392a9620841fc81791fce04d47d9873325f6291c18593730499015609b8dfa808b00b401a803f004618a4022800b19ee0fe4315982d28d61ccc0738a46808b00d4118802d004600ec088810b0c5200fc1ea85fb008a370c02a8e8d00e608e4410882b108e05e474a873317e2291c749862300fa39cc3618123249e20641af87991cdd01f60118131182d01ce1778e8280ab03f4a074045806a04440858231005a00fc1ea803b01fa0114aa580cf061661ec172404584c600d201dc02300ee00ec01a82db0d5a00fe27a8022807700d40118077007637f404880228077008c03b802d1a8a00ec0bc8fb4807704e40118077005a35140108fbb0bee08e4414887910423f9c07e823128c600d401d800308160f1405b84bf08923ebc39986c915ba5c549e88bd3062100ee0118077005a35140be840f08c604d4ba282a1276a3a6a01ac015005a00bc1e080352e0200eca77982b2aa500ee00a802f004601dc01a802d2e0224fc3c88706806b00bc1e0802d00460c1401a8151083e088c09a9054806b10a4011402f805a008c01780352e0202bc1158e6d0302415201ac0230476012cbd8826f138a015c09380ae805f008c017969512b100be0168c7b2595008e0178023008a00b41dc807d000600d401d807308324fe401f829900aa0194a9080af1f0101969fc80ed2136044401c86ff00ca304202acf5504dd00ee4da8035807600bc03e8003004617f402280fd07f2102c01a8fdd00ce583464f97452b660154760902b089210d49ff94ff0072005201dc02f008a00b41dc807d0c52002c1fc80351a864fe47ee909b007e019c30f8c9f00c20a641b581512896031a017c02d008a)))) (q (q (ReplayFast.packedGroup 6 0x2f7c21f8487041613bc0a74093a14e023a046d2b1301502160048607010a0bf488e4085a1ae1baa041c0b9268901d6607815500125692000c9050001017e08e829680ab02740694037812616b2015c2ff2c725ab2003c429021900060018d1b1a22346c02a92e11e3a3c8471185f3000e3c5c31f802b0476012c2088f11006e000426784d124263c6a01bce231e4217cc389860522920e742248fcd0d3900ae78b863f1c463c7401b8dd50056017c389896317da3fac3ad84492061017e7908e231baa00ac65088230fb617cc03a8f1c800f4b8478e803730ce3c7c003805e80eb30c4055405f89863752003c03725c2619c78f84211c4630f47908f1d22564ddc8a4804b1dea0fe4788844908c65d7430880a51f9a30b455e919b037e208438a87190c7618f499a87d708b2001c04291c907bd015668d80751e4501360a1811e80930d3481582c91e4a05a438782250296017c105819d034252bc581877e808716048a888c311be1ebc8ab401181220052004c00900860ee4008804900a21b7c021813d256e376498485d101ba027c09387bf0e5654d43bd8a972b2e01344d3944113ae27644a185691c0d013676b808300aa02fa008c04900a21b7c09e81a70dae01348ed801109621b749ac80510092010c2e880dd00121b7c093808d02160fbc6748186811b012402886df008604f495b8dd92612037404f82e4809b012402886df008604f495b8dd92612037404f82e50092010c02885d101ba002436f810b0a1a059a021c0490dae1b74394873301be2dc407990c103ea010c1f595488087037c65a874900921ca454b872301ba01440938043087e023401d40438012027c06e81270e66037c36e872916e20124028872321820f5465a80430a4a2bfc3058a970e261d6c07683f91c3e103c4ca804d017903b61ea91b52a5a487425e8dd51bfa36e46fa82e9268102369d089588087037c65a87490e66012486080510e521c8c95b8a9701ba027c00486dd0dbe049c3df96bf2a2603b4021803b26b233b2021d6211df226548fe842280131b74004872901be2dc465a873300a21b7c0938043293a05449bd89588087002406f8cb50e961ca439192e100a21b7c0938107008600ecaf089588087002406f8cb50e961b743948b710e464b8402887bf100e4fbc784804308f9002636f813d00a254d436f813d00a21b5c36e87bf02a6079c004808c82a7049c36f815302a23a745b687bf2daa1d34655802d0dbe04f402883f92b2e2bfc1518541076a0ac46e690952d46344c0d641538dba1b5c02886df2ade04f4902414faa5e022a028c0510dbe049c0a894411bb9039e0b88e6080a3014406fc6d70dba367c88b808a817f144457e40518ede3a7402890c10f7e1e9c38180bf0dbe049c0a8876f127e32d40a08df68107144475740518ede1efc3d3870300a21b74ad086df17b61b5c6dd8659121e55d406e8083196a3a74093883d157250545658c7d09fe541a028c6df0ede1efc3d387030106049c4bd8cb51d3a014427f8f1c81bb1b7c06e4083824e0e3436e876f0f7e1e9cad0870317b61b5c36f812712be36ec132865904e2243c49f8a270352020c0738a4b14d229ac06f815f0326156412c88b724b901263df8048828b05140a7414d83a259ba0a3c0050115023e002808e81eb03d43584143a182007209bc1d1217904d60e8945a8263074483b412ba14e0072091c1d10f8a41da03ac601003a607c03a9118800310040004121841e060a07dc3f919b903ce3df8dd081db0b6c6bd40d583a603b204ac215042201f200ec14301f603d400e809502d2080c03b85ff270e19f409a83b8812b007407d80f5012a5a345584095803a025427380fb023e03d44b585ff02621b9204ac0fb01ea04dc00e8ea91561007600e813c80af099c8ae401d812a03d44b580950246025407a80572ae60074255811f025601dc2ff87d30dca580c8c185a51ad2069406a817502a6048206acfb1103e26ea02bc07700ad0256095809501aa03cc296813681e703cc09540d581ea01dc13b808e803b04ac07a80770116023c00e919304ed007609e8077003a015e06a8056803b03d404581470256464c0a680f52ae652940c68157226a00720a6c0f512d6529c300918b2849051e095859301ea55cc2358147029a03540459193294905360d281478256164c091414381f6048a09ec0fb1b6504de03b83b901ab01dc0ab80d4826b38b404541318f96065a097c691257103de07a80f6825703d434080fb81ea01dc07d808e824703d42474121a75211d2079c0f50dae1db40ec80f2823f03d404740498092023a072c4132519035e46288fd0a3a098205ece4326a61512050c28b01423c5412b404d809a02f471382eb1c6902f617782ed1df501366df88fb1ba900c601886df005e0134296408daa6a38da018c031009b459404840318dbe1b6c371802f1666013491380310ede1dd406b960b00ba3304786953307ed00c6018817d05f21b6c182830305b600bc03b9535240a425405e8901121a0394059808d044a5ae42aa8d54809b1b7c0178b3302fa1b6c182830305b601dca358df70006395c2638d131f623ea44e894f8805f20e402680910dbe1b6c371800500ee023c045834d0f8a367c83b884520ee00140be9091005e107c1b784e107ce19fc605402fa2ca00bc9588fb329f2) (q (ReplayFast.packedGroup 6 0x24044db891320e605fc81080e88027023c41c8413082a00ec009810d12b1004e0ab803d002641ca01ec06b09ee004c02890c121d607d4248803c807720e420a841309ee051c946803b017a23c401f88f70a1e058c49f81411bf100fe478806b007b029c504807318da281201dc839218205fc2d48b9703ad00d604781232dae08940e88013026e54d43a38035007a58940668063007624e4b76403d801205346448305240d00d60e892052a6a048c3e282252e1a15540ee402180ee0132003c0ad00d600b41fc803509ee0014209800310a6396c7248611000e055c6dc916b1cba008401f83c510e6012c02784c71cb202e40298a0900fa119c0818e4f0ff618fc47e803c80a700d40028003005a104c0038db9015a01ac27b81571cb6008426393f1118a23f472c885322d60fe401f83c510e639747248611017210e403984671c9e18fc01ec81b0de63fa401e937b1c25013e29080c316a9012e01a8005000600b420980071efd00fe0168035082600140ab8e5d0006112476f839f219e1a6c0e98572807b396c3088a8f078a21cc7f38341244100d672b81db006a36e2003c007082d00860108003027245ac1098e490c2200f454784492bde3b7a01eca8f089203da01ac02109ee01bc20b802c804300149948e5709863962002c03d25c20c345e0800507aa065401a8e230042346a01ad32525c205f4c168bc1000a00d41e083d5009601642318449007e340c69c82e90bf618fcb94403fa64a4b840be803d061a2f04002803507820f54025846308da008472c803f1c9d00d60da8e5c800b4b840be846308da4c9402e8005006a35146a08cf71a72092c6914035800a0174c1683f9007a0c34970817d08c61124236932509ee02b401a8337129e0b9401b85fb2a8a208441187d70fb6014c0278f8f1e7e37cc1258f88809f3ad410b804e80a73edc7ce8f4f049637ea027d41d16ea4bbc5d880e10dea3fa47c18104806f37f46648f9f1f763e4c776946320a2013c08d88210faa085c0b68053006d00d601a8dfd02ee3c8a01ac067006a0184614929e80cf37740bb8ef480c31d8401a400580ba4c9472d818902fa3ff42318e4f007a0c3472492e11a0611b46dc982d07f21124718929502ee388c399894f1c3613cc70b8081000a01b4ba596d304fe384c034943b2432133c10d973a80bb60b41fc803d061a4b841e0817d08c611242369325032a012c02c80351ffa39647278d03007f396c7248189007e2384809403f8c224c940c4863f0fae4bbc26792131caa127440d4035815a00d47cf8fbb1a8a3e4c79181890c22013c1749353120e08e438d82171042208c3eb87db16ea18c42418481100100d681886390c7e19047ce8d391e2e3ae408a900b1d2100c634584ca8053018405c40138ede1dd4004808b0016112422f80130dc600a40188035086654cc69d893b198214a458e8213301500d63bc808b0016119c009845f0062391401482db0b261124004875b268a228c95880351cae3ed40388ebc806b022c01480090a6500c601480130016167c233808b00120c0c183893f25625c8c10e808e80530fe43bc87750ede022c00584670026167c22f844900121d6c0188b251982105c20c803f0a5a0b6cc0986a10052000c0e28d13006900fe3718b7280630fe4224875b1a7618e4014c2db127e005400180291a262e3c72e83070e0d004e005800924661e7c2cf846708be164c224808b0eea00c400b80750cfe055400983f509c200fc87292b1056d00fe1fa84e1007e0232009c7750ede002c2c98009246600c400b801300ea055422f84490116017403393d30a5251ac0464013888e004c750407589124b548804017828e1dd400585930062117c03f859f08ce022c3b78779001248cc03a841f2c0e4d1400b89ac80eb181c03a82450912486a03fc0310016167c233845f01160024209949b127e0344b914031810a4074042800b08be167c233859301161dbc3bc856100d6084c00492330842020c49f809500fe105c0518a43153a005c94680ab14be1b44253803115d902ae8d791b1292d005e223822f002e3fe49a182e4814713dc04a8083084202ac2e18087118222d405c853d2eae028c9468a93045e46bc52d40a3918a20145118185145d01fe05c807f14fa14f4bab8a77251a28a2042c00b08be084c2cf84490116002420c80b9010a02ec27b807f14fa2a04051871e81771064109808c810b002430386eb0d9614cc3ec92b1010a3d2c52b893f070e28e201fc1131af1002e00587750262022c0574031b10a14b2005c08b0eea1de4004803f0b4600c400583052292192459c94892e79002e018808b007e168c07887750ef202ec184808f03ae002c84740bb86062ce40474031811600fc2d180f1017600c464e8308807f00249198bd701161de40048bdf20de111486f800f002e619cb1f9343017e17c430385a3002a228c0018c870c92526c08881d705ca116c01f40bf97be1114837843f01161dd400485a30dd6303c64386a303ae0a82045c08b013f4304047408b8b32163c3b787750ef2024c2e5809f0dc61b6c0458441001703ac0a3834d10890016002800a817b00140c740b9800a2702055c005154d029e0028a18814b00149de40a3800a3872045c00517ae028c053820b09de03bc045409f800a1dd42c785990012024c2e5876f2466) (ReplayFast.packedGroup 6 0x848974015804e00cc011802f002a270cc0a80210052277c4858a08805300cc01180f529120ecc02098668043009c017802102d200aa00ac02f0029008e010802900460084047834d008d008e0118026802b002400a85a88067009c214802f015e023c010859b230614b4214859525b600cc8c1940d1302187c02440338042460c2cd8046805f00145724027811e009c017800f094623dc057402f8946009c01084f7011e14cc00488f705fe1694b1589e880530d4c04740278852027a010c3350041008e00281468043023c0a896d70dd223dc0a8400f801e0fe401680291a85001e1fc89c3004200b4003800f87f202da006c0b9010e1c7c4df4007a5625eca002c0050a4e002c047919121821c3437440058a4e002c047822d11e2001407c928d07ca1a8c80383e3000e082c04f929123de003c37440078fa215542a5879517ae017c8604005811e23c43e8822d0016148413a8005000e26dc011800d0831008e207907307fe59746608022801f149c29080a90c86436c79482c70d9d00160478003001e43042938521001613dc3748bdd15660d345df80052c8a0812002c005000e031c20c925f2ed500961d186fd08b1008e07183f680431c4c014401b80063e12007c00f09ea049459f400f9eaa018c47b8149028e07240968063044a00e489881db04160ee400295ad0a65000e00780031eaa00e4112806311ee006c09681d50a5a051c09492ad199644c404e86851771000e64e8033044a067c00180230026009c05a80c9004244340b58bb9004a00fa011c037001e1ccc001852d001d000e0018023001e1494374800f0006148401b807700661c241128005028e00bcaca80cd018a1a145dc80a1034644c2017c1470046003c05a80c9005e168201bc0330e12003c0028003000e008c47b90c116722acc3c587692b5a3c52019c147018e02440078003000e008c0028033002623c4233900717ba3782019c0cf0122003c0018007007600ca017c3bb077a00ba019c00f00060fe40118d690122112400285a507f9000e0a3800f006608940cf8709008a000c35180f9251a401caec8f15095e3ca4271852a8007008c0198709008a003c1128d1d0096004c3e890c100060094b7340038a5e09d406a80050006032405a8119033e02b401e8109051a5fbc78a8ecd01320d64bc78f7f014a0b6c10380371a89012e27b80b9014a043a022c00f044a13dc05680cd018a009c29586851772036c05c808700ae26fa019c091008a464c007803300460014803846711e226d46b491fc808b01141e980ad017224fc04389b904223492022c00f000a140a01dc00508322b748de8467258900ce0038078801f003c0cf809b27520ee40198377007637ac74e403b801e06ac0cf802303e207ec06590a7008a169401d4045801e067c04d93a901b2107a019c023001e067c04d81f103f6032c06081fd028e00cc3cb8375052e011424a804d1fb9011600781fd033e07c40fd80cb0122026c06c93a901820ee401180330f2e0dd40a38297008a1e54853844900964504026d10d0c8d012ead982e51312100caaa404586a6191a019c00f0356026c019814703fa067c06393a90772017c35192630122036409596e508e500ce007819f01364ea41de83b8801f003c1dc8033044a15ca019c045001f003c0198023007e0be4374403fae260a2c1bc400f967a003c01f8eab182a0de201fc00f214e00cc01183bb041600fc886831b02d230fc4d6403f89d2033c2d5962b06fa0de407e841f075600ee6b492b118fe01ec05c400f801e00ea01ec28b028d003e14982250ae60d34019800f004e11b4a35841f1401003e01e8063004604ac05a805505f258acabe800e807b5b9c17c803b8066008c374403380261f2c019835106a626b486984f5007608941498573007a5b9c949858b0ea229cc20f829f122100f60a3857309ea434c4d6809d1bda0a2c2758f151dae56bc54480cd0d0a107c14f403b80660d4c27a89ad001224fc24689c480671f2c59c80448047008c005801d0e9a02bc85e402f995a1d5c0d58ded05161e9c51e978f0415009e0cf812d043500963e88b3905f2419a00cc2250b3e074409a96d70f8a1b8c1828023240a5b3c0ef958b2102051c03280c5218a0062010c00b00261ba200bc0d722a1005647b808e80030004016401398d24302007c0a51be1002e4f68093002645940a889b70042003c001800b115e0042005c00f136e008400a90730016244a00ac025001226dc00b802100264594188957d15ba2d54adc858f06de00bc1a28bf4801f18141e8800f004200240138005002a04ec009916502a226dc9199207088a1b2c73f896d0201009e00987c30b1e174c3cf86050c3a07c42ad4025936e005c1e180032c6a03ea00bd165121a594401680072bee429c0098021120200240008b01002e41ca009c9ed001245940128013011d00960488033010d004e8b2893f2c5e270c05c87b32962277a000c06b000e04340004007807602e400384f700d6023c4dc808701c204bc013400796da004c2248413082a0fe401280072a42000a012c405016601dc009841526f6016cb6d8e5f0f4e00ec550400780ee001c722844908fa11dc0bf8421004a000c7188e131cba392400a83c510e621dc3eb8fe70fe602249ba403b81ca051a009c8390826105400a81570026))) (q (q (ReplayFast.packedGroup 4 0x240478007017226fc0578a85004602e48a888c311be2314455884f100a06bc1fc89b10016270c00789ad0412516409f8028801f1f2c1a98d0513765d4427c400b8172543c00b89ad221a26ba002c08f0012051c00290a68013023c004800b005a02e44da89bf127e02bc04380b70f72472c0dd81168017002c0478007136a05648c1800e8017023c004c013001e26d2003c08f0032004400489c30016001c0918019136a00d40a380b9136e26fc04389bd27d223044489501038100460748010803300bc00e8019011d0076047801d005e002c4df835313860d3448589ae803b24fc019800913861474005801d004e3c74047802121d60eb457d81f30af60504a3c8dd50242005464b92db015a481485e950d255611e2013c9c3011e00cc28e80b90f7200ac04383a10322009a019c00b137d00be047800b137e002c00e802f256e167c057402f8016007405c802f0b3e04d40a380090e8e001c4e1851d136a481c01a900708f626e40568859010d00bea20815128e63772015c00b003a02bc95b89b0805314440a2876b27aa528c266873b21261e4443982f3108e0b12013d2b9118620342bd922303da03fc07340238716010a010c593034d00565e28015066e023c011800900420eb2011c08f004e005419b802f006616a447b852d0043) (ReplayFast.packedGroup 3 0x51d48c0828f172a04cc3b1950d13021aa44dc83d31cf50046002852d0003003c0478009001624fc00189b10e820e8405c91511182224446288b10f5a00048b18011138626eca1086f507a61134345801f028d0006007808f0012002c49f800313621d0405c9151118a214445888c90f5a0fe44d78001066e14444098139002626ec8dc802500620c5a000c8f7077244bc0004013935e002c49f808f0a22004c00ac90b1385004e8c182d1135a2fcc76b4003844a02e48a888c11122067c001801b03ba04e400a80b107720cdc9b789bb0316004605c926d26ae0f4c62389b8801f001c4e2400b800e271404381af000a)) (q (ReplayFast.packedGroup 2 0x3c2bc80870016023c0048005001e24fc0038003000200348c181f8801b00544d74001811e0024007800b127e000c4d89163138600041a689ad07123d7a000c00b011e00240028097001e24fc8b189c3000213dc00189b10e82089405c91511186237c0038b39028e1e343c7801102d2503481581f9001a) (ReplayFast.packedGroup 0 0x5137e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40119 : (runProg 6 (evenMask 217) (s40119,get4 s40119 0) p40119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6421 := (m.poolC false [24, 39] [30] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h40 h76 h84 h86 h88 h94 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4189 u20 20) u22 22) u84 84) u86 86)
  have u81 := (R (R (R (R Z4190 u20 20) u22 22) u84 84) u86 86)
  have u33 := (R (R (R (R Z4191 u20 20) u22 22) u84 84) u86 86)
  have u97 := (R (R (R (R Z4192 u20 20) u22 22) u84 84) u86 86)
  have u12 := (R (R (R (R (R Z4921 u20 20) u22 22) u76 76) u84 84) u86 86)
  have u42 := (R (R (R (R (R Z5201 u20 20) u22 22) u84 84) u86 86) u106 106)
  have good : Claims4 f s40119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R (R Z5275 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1826,Z6288,Z1826,Z1826⟩,⟨(R u113 Z2573 113),Z7159,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3645,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1141,(R (R Z5380 u22 22) u86 86),Z1141,Z1141⟩,⟨Z1989,Z6556,Z1989,Z1989⟩,⟨(R Z2803 u86 86),(R Z7344 u94 94),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z364,Z3863,Z364,Z364⟩,⟨Z1328,Z5719,Z1328,Z1328⟩,⟨Z2247,Z6754,Z2247,Z2247⟩,⟨(R u127 Z3049 127),Z7643,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u12 Z587 12),Z5116,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1501,Z6064,Z1501,Z1501⟩,⟨Z2364,(R Z6984 u94 94),Z2364,Z2364⟩,⟨(R u63 Z3234 63),Z7761,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),(R (R Z5312 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R (R Z6424 u40 40) u104 104),Z1871,Z1871⟩,⟨(R Z2645 u116 116),Z7228,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3701,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5412 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u42 Z2090 42),Z6596,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z2850 127),Z7424,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4752 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1376,Z5803,Z1376,Z1376⟩,⟨Z2273,(R Z6829 u94 94),Z2273,Z2273⟩,⟨(R Z3094 u58 58),(R (R (R Z7670 u40 40) u104 104) u116 116),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),Z5178,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6096,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2395 u106 106),(R (R Z7016 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3259 127),Z7808,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R (R Z5335 u22 22) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨(R Z1919 u97 97),(R (R Z6467 u40 40) u104 104),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2707 49),Z7252,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z275,Z3758,Z275,Z275⟩,⟨(R Z1259 u17 17),Z5526,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u42 Z2147 42),(R (R Z6640 u40 40) u104 104),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u49 Z2930 49),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z5058 u20 20) u84 84),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u12 Z1404 12),Z5964,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2319,(R (R Z6865 u40 40) u104 104),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z7703 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z693,(R (R (R (R Z5205 u20 20) u22 22) u84 84) u86 86),Z693,Z693⟩,⟨Z1712,Z6182,Z1712,Z1712⟩,⟨(R Z2476 u40 40),(R Z7050 u116 116),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3292 127),(R Z7837 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3601,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5360 u22 22) u86 86),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1956,(R Z6514 u94 94),Z1956,Z1956⟩,⟨Z2767,Z7279,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1291,Z5573,Z1291,Z1291⟩,⟨Z2223,(R Z6702 u116 116),Z2223,Z2223⟩,⟨(R u122 Z3006 122),(R (R Z7598 u40 40) u104 104),(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5077 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z6008,Z1452,Z1452⟩,⟨Z2348,Z6909,Z2348,Z2348⟩,⟨Z3197,(R Z7738 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5239 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1796,Z6214,Z1796,Z1796⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7123 u94 94),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3446,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R (R Z5281 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1833,(R (R Z6322 u40 40) u104 104),Z1833,Z1833⟩,⟨(R u113 Z2577 113),(R Z7164 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3661,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R (R Z5385 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2015,Z6572,Z2015,Z2015⟩,⟨(R u63 Z2811 63),(R (R Z7355 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3874,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1335 u94 94),Z5723,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u12 Z2251 12),(R (R Z6772 u40 40) u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 Z3057 127),Z7647,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u12 Z591 12),Z5144,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1507,(R (R Z6074 u40 40) u104 104),Z1507,Z1507⟩,⟨Z2368,Z6993,Z2368,Z2368⟩,⟨(R u63 Z3247 63),(R (R Z7769 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),(R (R Z5317 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u33 33),Z6434,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2658,(R Z7235 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5417 u22 22) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2125,Z6608,Z2125,Z2125⟩,⟨Z2860,(R (R (R Z7437 u40 40) u94 94) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4775 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z5812,Z1383,Z1383⟩,⟨(R Z2289 u106 106),Z6839,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u122 Z3100 122),Z7678,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z659 79),Z5189,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6124,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2400 u106 106),(R (R Z7020 u40 40) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3264,(R (R Z7818 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3557,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,(R (R Z5339 u22 22) u86 86),Z934,Z934⟩,⟨Z1924,Z6478,Z1924,Z1924⟩,⟨(R u113 Z2727 113),(R (R Z7258 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z286,Z3762,Z286,Z286⟩,⟨Z1264,Z5536,Z1264,Z1264⟩,⟨(R (R u42 Z2157 42) u58 58),(R (R Z6645 u40 40) u104 104),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7480 u116 116),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z491,(R (R Z5062 u20 20) u84 84),Z491,Z491⟩,⟨(R u12 Z1413 12),Z5980,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2329,Z6870,Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z702,(R (R Z5213 u20 20) u84 84),Z702,Z702⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z6190 u94 94),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨Z2492,(R Z7079 u116 116),Z2492,Z2492⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨Z139,Z3616,Z139,Z139⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5367 u22 22) u86 86),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1960,(R (R Z6522 u94 94) u116 116),Z1960,Z1960⟩,⟨(R Z2778 u22 22),(R Z7287 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3817,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1299,Z5589,Z1299,Z1299⟩,⟨Z2230,(R Z6720 u94 94),Z2230,Z2230⟩,⟨(R u122 (R Z3014 u106 106) 122),(R (R Z7614 u40 40) u104 104),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5083 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1456,Z6022,Z1456,Z1456⟩,⟨Z2352,Z6923,Z2352,Z2352⟩,⟨Z3201,Z7746,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5248 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1800,(R Z6222 u116 116),Z1800,Z1800⟩,⟨(R u113 Z2530 113),Z7131,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R Z5299 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1848,(R Z6408 u94 94),Z1848,Z1848⟩,⟨(R u49 Z2597 49),Z7179,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3680,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1162 88),(R (R Z5389 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),Z6578,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z7370 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3880,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1355,Z5757,Z1355,Z1355⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z6807 u94 94),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z3068,(R (R Z7653 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z621 15),Z5153,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,Z6080,Z1516,Z1516⟩,⟨Z2378,Z6999,Z2378,Z2378⟩,⟨(R u127 Z3251 127),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R (R Z5326 u22 22) u86 86),Z864,Z864⟩,⟨Z1899,(R Z6452 u94 94),Z1899,Z1899⟩,⟨(R Z2670 u20 20),(R (R (R Z7241 u40 40) u94 94) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z251,Z3719,Z251,Z251⟩,⟨Z1239,Z5509,Z1239,Z1239⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z6630 u40 40) u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7449,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4788 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z5853,Z1390,Z1390⟩,⟨(R Z2293 u76 76),Z6846,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u122 Z3110 122),(R Z7689 u94 94),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z676,(R (R (R (R Z5196 u20 20) u22 22) u84 84) u86 86),Z676,Z676⟩,⟨(R Z1627 u24 24),Z6134,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7032,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z7823 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5346 u22 22) u86 86),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1932,(R Z6496 u94 94),Z1932,Z1932⟩,⟨(R u113 Z2738 113),Z7267,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z295,Z3767,Z295,Z295⟩,⟨(R Z1282 u81 81),Z5542,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2191,Z6655,Z2191,Z2191⟩,⟨(R u113 Z2955 113),Z7573,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5068 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1427,Z5994,Z1427,Z1427⟩,⟨Z2339,Z6884,Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,(R (R Z5224 u20 20) u84 84),Z710,Z710⟩,⟨(R (R Z1763 u97 97) u106 106),Z6198,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2503,(R Z7107 u94 94),Z2503,Z2503⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3620,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1064,(R (R Z5371 u22 22) u86 86),Z1064,Z1064⟩,⟨Z1970,Z6540,Z1970,Z1970⟩,⟨Z2787,Z7322,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1311 u58 58),Z5621,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2238,Z6731,Z2238,Z2238⟩,⟨Z3018,Z7623,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5087 u22 22) u86 86),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1490,Z6040,Z1490,Z1490⟩,⟨Z2356,(R Z6971 u94 94),Z2356,Z2356⟩,⟨Z3211,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5259 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u97 97),Z6260,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2541,Z7135,Z2541,Z2541⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3463,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 (R u12 Z764 12) 15),(R (R Z5307 u20 20) u84 84),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6416,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2633 113),Z7197,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1216 88),(R (R Z5406 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2083,Z6586,Z2083,Z2083⟩,⟨(R u127 Z2841 127),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3884,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1369,Z5779,Z1369,Z1369⟩,⟨Z2259,Z6819,Z2259,Z2259⟩,⟨Z3088,Z7665,Z3088,Z3088⟩⟩,⟨⟨Z643,Z5164,Z643,Z643⟩,⟨(R Z1525 u22 22),Z6088,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2388,(R (R Z7009 u40 40) u104 104),Z2388,Z2388⟩,⟨(R u127 Z3255 127),(R (R Z7798 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z888 u17 17) u20 20),(R (R Z5330 u22 22) u86 86),(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨Z1907,Z6460,Z1907,Z1907⟩,⟨Z2700,(R Z7246 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R Z270 u22 22),Z3739,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1251,Z5515,Z1251,Z1251⟩,⟨(R u42 Z2140 42),(R (R Z6635 u40 40) u104 104),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u88 Z2900 88),(R (R Z7461 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z459,(R (R Z4797 u22 22) u86 86),Z459,Z459⟩,⟨Z1395,(R (R Z5926 u40 40) u104 104),Z1395,Z1395⟩,⟨Z2312,(R (R Z6856 u40 40) u104 104),Z2312,Z2312⟩,⟨Z3124,(R Z7693 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z688,(R (R (R (R Z5200 u20 20) u22 22) u84 84) u86 86),Z688,Z688⟩,⟨(R Z1631 u24 24),(R (R Z6144 u40 40) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7046 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z7828 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z962,(R (R Z5354 u22 22) u86 86),Z962,Z962⟩,⟨Z1942,(R (R (R Z6507 u40 40) u94 94) u104 104),Z1942,Z1942⟩,⟨(R u113 Z2745 113),(R (R Z7274 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3795,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1287 u81 81),Z5547,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2214,(R Z6663 u116 116),Z2214,Z2214⟩,⟨(R u122 Z2995 122),(R (R Z7585 u94 94) u116 116),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z512,(R (R Z5072 u20 20) u84 84),Z512,Z512⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z6003 u40 40) u104 104),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2343,Z6896,Z2343,Z2343⟩,⟨Z3175,(R (R Z7724 u94 94) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z719,(R (R Z5231 u20 20) u84 84),Z719,Z719⟩,⟨(R Z1787 u33 33),(R (R Z6207 u40 40) u104 104),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2510 49),Z7113,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3319⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3639,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5376 u22 22) u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z1974 u104 104),(R (R Z6544 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2796,(R (R Z7336 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u122 Z1318 122),Z5668,(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R u42 Z2243 42),Z6743,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3030 63),(R Z7638 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u12 Z580 12),Z5105,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1494 u94 94),Z6054,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u42 Z2360 42),Z6977,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u122 Z3220 122),(R Z7756 u116 116),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5267 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,(R (R Z6268 u40 40) u104 104),Z1818,Z1818⟩,⟨(R u49 Z2547 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R Z5276 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1827,Z6302,Z1827,Z1827⟩,⟨(R u113 Z2574 113),(R Z7160 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z194,Z3647,Z194,Z194⟩,⟨Z1142,(R (R Z5381 u22 22) u86 86),Z1142,Z1142⟩,⟨Z1990,(R Z6558 u116 116),Z1990,Z1990⟩,⟨(R Z2804 u86 86),(R (R (R Z7346 u40 40) u94 94) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3864,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u122 Z1329 122),Z5720,(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2248,(R (R Z6757 u40 40) u104 104),Z2248,Z2248⟩,⟨(R u127 Z3050 127),Z7644,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u12 Z588 12),Z5129,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1503,Z6068,Z1503,Z1503⟩,⟨(R u42 Z2365 42),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3237 63),(R Z7763 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),(R (R Z5313 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1873,Z6426,Z1873,Z1873⟩,⟨Z2652,(R (R Z7231 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z233 65),Z3704,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5413 u22 22) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2099,(R (R Z6602 u40 40) u104 104),Z2099,Z2099⟩,⟨(R u127 Z2852 127),(R (R Z7427 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4757,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1377,Z5805,Z1377,Z1377⟩,⟨Z2274,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2274,Z2274⟩,⟨(R Z3095 u58 58),(R (R Z7671 u40 40) u104 104),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u79 Z656 79),Z5179,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6102,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2396 u106 106),(R (R Z7017 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3260 127),(R Z7809 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z914 u81 81) u84 84),(R (R Z5336 u22 22) u86 86),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨(R Z1920 u97 97),(R (R Z6468 u40 40) u104 104),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u49 Z2717 49),Z7253,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z277,Z3759,Z277,Z277⟩,⟨(R Z1260 u17 17),Z5528,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u42 Z2149 42),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u49 Z2932 49),(R (R Z7472 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R (R Z5059 u20 20) u84 84),(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u12 Z1406 12),Z5968,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2326,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2326,Z2326⟩,⟨(R u63 Z3139 63),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z694,(R (R (R (R Z5206 u20 20) u22 22) u84 84) u86 86),Z694,Z694⟩,⟨(R u42 Z1723 42),Z6184,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2477,(R (R Z7061 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u127 Z3293 127),(R Z7843 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3602,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z969 u81 81),(R (R Z5362 u22 22) u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1957,(R Z6516 u94 94),Z1957,Z1957⟩,⟨(R Z2775 u22 22),Z7283,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3811,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1293,Z5577,Z1293,Z1293⟩,⟨Z2224,Z6713,Z2224,Z2224⟩,⟨(R u122 Z3009 122),(R (R Z7605 u40 40) u104 104),(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5078 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1453,Z6014,Z1453,Z1453⟩,⟨(R u42 Z2349 42),(R (R Z6910 u40 40) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3198 u58 58),(R (R Z7741 u40 40) u104 104),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5243 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1797,Z6216,Z1797,Z1797⟩,⟨(R u113 Z2525 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3451,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z757 79),(R (R Z5282 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,(R (R Z6324 u40 40) u104 104),Z1834,Z1834⟩,⟨Z2594,Z7165,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3663,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R (R Z5386 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2016,(R (R Z6574 u40 40) u104 104),Z2016,Z2016⟩,⟨(R u63 Z2814 63),Z7357,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3875,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1341,Z5724,Z1341,Z1341⟩,⟨(R u12 Z2252 12),Z6777,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3061 127),Z7648,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,Z5146,Z618,Z618⟩,⟨Z1510,(R (R Z6075 u40 40) u104 104),Z1510,Z1510⟩,⟨Z2372,(R (R Z6994 u40 40) u104 104),Z2372,Z2372⟩,⟨(R u127 Z3248 127),(R (R Z7776 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z793 79),(R (R Z5319 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u33 33),(R Z6438 u116 116),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2664,Z7236,Z2664,Z2664⟩⟩,⟨⟨Z244,Z3710,Z244,Z244⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5432,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6612,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z2870,(R Z7442 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4780 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1387,Z5813,Z1387,Z1387⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6841 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u122 Z3101 122),(R Z7679 u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5193 u20 20) u22 22) u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6128 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2401,Z7027,Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R (R Z7819 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z935,(R (R Z5341 u22 22) u86 86),Z935,Z935⟩,⟨Z1929,Z6480,Z1929,Z1929⟩,⟨(R u113 Z2731 113),Z7261,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z288,Z3763,Z288,Z288⟩,⟨Z1265,Z5537,Z1265,Z1265⟩,⟨(R (R u42 Z2159 42) u58 58),(R (R Z6646 u40 40) u104 104),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7567 u94 94),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z502,(R (R Z5063 u20 20) u84 84),Z502,Z502⟩,⟨(R Z1416 u20 20),(R Z5986 u94 94),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2330,Z6874,Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,(R (R Z5214 u20 20) u84 84),Z704,Z704⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z6192 u94 94),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2493,(R (R Z7100 u40 40) u104 104),Z2493,Z2493⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5368 u22 22) u86 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1967,Z6534,Z1967,Z1967⟩,⟨(R Z2779 u22 22),(R Z7290 u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3823,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1300,Z5599,Z1300,Z1300⟩,⟨Z2235,(R (R Z6724 u40 40) u104 104),Z2235,Z2235⟩,⟨(R u122 (R Z3015 u106 106) 122),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5084 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1465,Z6030,Z1465,Z1465⟩,⟨(R u42 Z2353 42),(R (R Z6925 u40 40) u104 104),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R Z3203 u58 58),(R (R Z7748 u40 40) u104 104),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5249 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z6244,Z1808,Z1808⟩,⟨(R u113 Z2531 113),Z7132,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R (R Z5301 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1853,Z6410,Z1853,Z1853⟩,⟨(R u49 Z2598 49),(R (R Z7181 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3682,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1168,(R (R Z5392 u22 22) u86 86),Z1168,Z1168⟩,⟨(R Z2027 u104 104),Z6580,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z7377 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3881,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1356,Z5759,Z1356,Z1356⟩,⟨(R u42 Z2256 42),Z6808,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3071,Z7655,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),Z5159,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,Z6082,Z1519,Z1519⟩,⟨Z2382,(R (R Z7002 u40 40) u104 104),Z2382,Z2382⟩,⟨(R u127 Z3252 127),(R (R Z7780 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z885 u17 17) u20 20) u22 22),(R (R Z5327 u22 22) u86 86),(R (R (R Z885 u17 17) u20 20) u22 22),(R (R (R Z885 u17 17) u20 20) u22 22)⟩,⟨Z1900,Z6454,Z1900,Z1900⟩,⟨(R Z2671 u20 20),(R Z7243 u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z258,Z3721,Z258,Z258⟩,⟨Z1242,Z5510,Z1242,Z1242⟩,⟨(R Z2135 u97 97),(R (R Z6631 u40 40) u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7454 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4789 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z5858,Z1392,Z1392⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6849 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u122 Z3113 122),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z679,(R (R (R (R Z5197 u20 20) u22 22) u84 84) u86 86),Z679,Z679⟩,⟨(R Z1628 u24 24),Z6136,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7041,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5350 u22 22) u86 86),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1933,(R Z6498 u94 94),Z1933,Z1933⟩,⟨(R u113 Z2739 113),Z7270,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3774,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1283 u81 81),Z5543,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2204,Z6656,Z2204,Z2204⟩,⟨(R u113 Z2956 113),(R Z7575 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5069 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1433,Z5996,Z1433,Z1433⟩,⟨Z2340,Z6889,Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R Z7718 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,(R (R Z5225 u20 20) u84 84),Z712,Z712⟩,⟨Z1765,Z6200,Z1765,Z1765⟩,⟨(R Z2504 u104 104),Z7108,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3316⟩⟩,⟨⟨⟨Z174,Z3632,Z174,Z174⟩,⟨Z1065,(R (R Z5372 u22 22) u86 86),Z1065,Z1065⟩,⟨(R Z1971 u104 104),(R (R Z6541 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2790,(R (R Z7325 u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1313 u58 58),Z5654,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2240,(R Z6737 u94 94),Z2240,Z2240⟩,⟨(R u63 Z3019 63),(R Z7633 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u12 Z576 12),Z5091,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1491,Z6042,Z1491,Z1491⟩,⟨Z2357,Z6972,Z2357,Z2357⟩,⟨(R u122 Z3214 122),(R (R Z7752 u40 40) u104 104),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5260 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u97 97),Z6264,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u49 Z2542 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨Z35,Z3464,Z35,Z35⟩,⟨(R u15 (R u12 Z765 12) 15),(R (R Z5308 u20 20) u84 84),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1868 u116 116),(R (R Z6421 u40 40) u104 104),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2634 113),(R (R Z7220 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1217 88),(R (R Z5407 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u42 Z2084 42),Z6587,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2846 127),(R (R Z7381 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,Z5782,Z1370,Z1370⟩,⟨(R u12 Z2260 12),(R (R Z6822 u40 40) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3089,(R (R Z7667 u40 40) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z645 79),Z5166,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1526 u22 22),(R Z6090 u116 116),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2389,Z7011,Z2389,Z2389⟩,⟨(R u127 Z3256 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z889 u17 17) u22 22),(R (R Z5331 u22 22) u86 86),(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨Z1913,Z6462,Z1913,Z1913⟩,⟨(R u49 Z2701 49),Z7249,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3746,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1254,Z5519,Z1254,Z1254⟩,⟨(R u42 Z2141 42),(R (R Z6636 u40 40) u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7468 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R (R Z4798 u22 22) u86 86),(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u12 Z1397 12),Z5956,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2313,Z6858,Z2313,Z2313⟩,⟨(R u63 Z3125 63),(R (R Z7694 u94 94) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z689,(R (R (R (R Z5202 u20 20) u22 22) u84 84) u86 86),Z689,Z689⟩,⟨(R u88 Z1649 88),Z6156,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7047,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5355 u22 22) u86 86),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1943,(R (R (R Z6508 u40 40) u94 94) u104 104),Z1943,Z1943⟩,⟨Z2750,(R (R (R Z7275 u40 40) u104 104) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨Z1288,Z5553,Z1288,Z1288⟩,⟨Z2217,Z6676,Z2217,Z2217⟩,⟨(R u122 Z2998 122),(R (R Z7590 u40 40) u104 104),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5074 u22 22) u86 86),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6004 u40 40) u104 104),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2344,(R Z6898 u116 116),Z2344,Z2344⟩,⟨Z3177,(R (R Z7730 u94 94) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5236 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1788 u33 33),(R (R Z6208 u40 40) u104 104),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2514 49),(R Z7118 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3320⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3641,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5377 u22 22) u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1975,Z6546,Z1975,Z1975⟩,⟨Z2800,Z7338,Z2800,Z2800⟩⟩,⟨⟨Z349,Z3858,Z349,Z349⟩,⟨Z1322,Z5679,Z1322,Z1322⟩,⟨(R u42 Z2244 42),Z6744,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3031 63),(R Z7639 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u12 Z581 12),Z5109,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1495 u94 94),Z6056,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u42 Z2361 42),Z6980,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3227 u94 94),Z7757,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5268 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1820,Z6272,Z1820,Z1820⟩,⟨(R u49 Z2548 49),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R (R Z5277 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,Z6310,Z1828,Z1828⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7161,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1153 u24 24),(R (R Z5382 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2001 u40 40),Z6562,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2805 u86 86),(R Z7348 u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3866,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u122 Z1330 122),Z5721,(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u12 Z2249 12),Z6759,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 Z3051 127),(R (R Z7645 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u12 Z589 12),Z5134,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1504,Z6070,Z1504,Z1504⟩,⟨(R u42 Z2366 42),(R Z6987 u94 94),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3238 63),Z7764,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),(R (R Z5314 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1874,Z6428,Z1874,Z1874⟩,⟨Z2653,Z7233,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z237 65),Z3706,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5414 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2109 u33 33),(R (R Z6603 u40 40) u104 104),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2855,Z7429,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4768 u20 20) u22 22) u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z5807,Z1381,Z1381⟩,⟨Z2276,(R Z6834 u94 94),Z2276,Z2276⟩,⟨Z3096,Z7673,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),Z5183,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6104,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2397 u106 106),(R (R Z7018 u40 40) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3261 127),Z7810,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z87,Z3543,Z87,Z87⟩,⟨(R (R Z915 u81 81) u86 86),(R (R Z5337 u22 22) u86 86),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨(R Z1922 u97 97),Z6470,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u49 Z2719 49),(R Z7254 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z282,Z3760,Z282,Z282⟩,⟨(R Z1261 u17 17),Z5532,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u42 Z2151 42),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7475,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z5060 u20 20) u84 84),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1407,Z5970,Z1407,Z1407⟩,⟨Z2327,(R (R Z6867 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z7707 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,(R (R (R (R Z5207 u20 20) u22 22) u84 84) u86 86),Z695,Z695⟩,⟨(R Z1735 u33 33),Z6186,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2478 u40 40),Z7062,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3294 127),(R Z7846 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,(R (R Z5363 u22 22) u86 86),Z1023,Z1023⟩,⟨Z1958,(R Z6518 u94 94),Z1958,Z1958⟩,⟨(R Z2776 u22 22),(R Z7284 u116 116),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u15 Z317 15),Z3813,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1294,Z5583,Z1294,Z1294⟩,⟨Z2225,Z6714,Z2225,Z2225⟩,⟨(R u122 (R Z3012 u106 106) 122),(R (R Z7612 u40 40) u104 104),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5079 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1454,Z6016,Z1454,Z1454⟩,⟨Z2350,(R Z6914 u116 116),Z2350,Z2350⟩,⟨(R Z3199 u58 58),Z7743,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5245 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1798,Z6218,Z1798,Z1798⟩,⟨(R u113 Z2526 113),(R Z7126 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R (R Z5283 u20 20) u84 84),Z758,Z758⟩,⟨Z1838,(R Z6338 u116 116),Z1838,Z1838⟩,⟨(R u49 Z2595 49),(R Z7167 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3665,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1159 88),(R (R Z5387 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2022,(R (R Z6575 u40 40) u104 104),Z2022,Z2022⟩,⟨(R u63 Z2815 63),(R (R Z7363 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3878,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1343,Z5749,Z1343,Z1343⟩,⟨(R u42 Z2253 42),Z6783,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3062 127),(R Z7649 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z619 15),Z5149,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1512,(R (R Z6076 u40 40) u104 104),Z1512,Z1512⟩,⟨Z2376,Z6996,Z2376,Z2376⟩,⟨(R u127 Z3249 127),(R (R Z7777 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z794 79),(R (R Z5323 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1894 u33 33),Z6442,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2668,(R Z7238 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨Z1235,Z5452,Z1235,Z1235⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6618 u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R Z2880 u40 40),(R (R Z7446 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4785 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5816,Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u106 106),Z6843,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3107,Z7680,Z3107,Z3107⟩⟩,⟨⟨Z669,(R (R (R (R Z5194 u20 20) u22 22) u84 84) u86 86),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6130,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7028 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5342 u22 22) u86 86),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z1930,(R Z6482 u116 116),Z1930,Z1930⟩,⟨(R u113 Z2732 113),(R Z7262 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z291,Z3764,Z291,Z291⟩,⟨Z1267,Z5538,Z1267,Z1267⟩,⟨(R (R u42 Z2162 42) u58 58),(R (R Z6647 u40 40) u104 104),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u113 Z2952 113),Z7568,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5064 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1421,(R Z5988 u94 94),Z1421,Z1421⟩,⟨Z2331,(R Z6875 u116 116),Z2331,Z2331⟩,⟨(R u127 Z3154 127),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z706,(R (R Z5222 u20 20) u84 84),Z706,Z706⟩,⟨(R Z1761 u97 97),Z6194,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2501 u104 104),Z7102,(R Z2501 u104 104),(R Z2501 u104 104)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3618,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5369 u22 22) u86 86),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1968,Z6536,Z1968,Z1968⟩,⟨Z2781,Z7297,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z334 79),Z3826,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1302,Z5606,Z1302,Z1302⟩,⟨Z2236,Z6726,Z2236,Z2236⟩,⟨(R u122 (R Z3016 u106 106) 122),(R (R Z7616 u40 40) u104 104),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5085 u22 22) u86 86),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1470,Z6032,Z1470,Z1470⟩,⟨(R u42 Z2354 42),(R (R Z6939 u40 40) u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u122 Z3208 122),(R (R Z7749 u40 40) u104 104),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5253 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,Z6248,Z1809,Z1809⟩,⟨(R u113 Z2534 113),Z7133,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R (R Z5302 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1859,Z6412,Z1859,Z1859⟩,⟨(R u49 Z2610 49),Z7194,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3683,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R (R Z5396 u22 22) u86 86),Z1171,Z1171⟩,⟨(R Z2028 u104 104),Z6582,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z7378 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3882,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1364,Z5775,Z1364,Z1364⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R Z6811 u40 40) u104 104),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z3079,Z7658,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z632 15),Z5160,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1521 u22 22),Z6084,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2383,Z7005,Z2383,Z2383⟩,⟨(R u127 Z3253 127),(R Z7788 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z886 u17 17) u20 20) u22 22),(R (R Z5328 u22 22) u86 86),(R (R (R Z886 u17 17) u20 20) u22 22),(R (R (R Z886 u17 17) u20 20) u22 22)⟩,⟨Z1901,Z6456,Z1901,Z1901⟩,⟨(R Z2672 u20 20),(R Z7244 u94 94),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z262,Z3733,Z262,Z262⟩,⟨Z1247,Z5511,Z1247,Z1247⟩,⟨(R u42 Z2137 42),(R (R Z6632 u40 40) u104 104),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7457,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4790 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z5865,Z1393,Z1393⟩,⟨Z2295,Z6851,Z2295,Z2295⟩,⟨Z3116,(R Z7691 u94 94),Z3116,Z3116⟩⟩,⟨⟨Z682,(R (R (R (R Z5198 u20 20) u22 22) u84 84) u86 86),Z682,Z682⟩,⟨Z1629,(R (R Z6142 u40 40) u104 104),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7042 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7825 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z960,(R (R Z5352 u22 22) u86 86),Z960,Z960⟩,⟨Z1934,(R Z6500 u94 94),Z1934,Z1934⟩,⟨(R u113 Z2743 113),(R (R Z7272 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3793,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1285 u81 81),Z5545,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2211,Z6660,Z2211,Z2211⟩,⟨(R u113 Z2958 113),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5070 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5998,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2341,Z6891,Z2341,Z2341⟩,⟨(R u127 Z3165 127),(R Z7721 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,(R (R Z5226 u20 20) u84 84),Z715,Z715⟩,⟨Z1770,(R (R Z6205 u40 40) u104 104),Z1770,Z1770⟩,⟨(R Z2505 u104 104),(R (R Z7111 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3317⟩⟩,⟨⟨⟨Z180,Z3633,Z180,Z180⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5373 u22 22) u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1972 u104 104),(R (R Z6542 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2791,(R Z7332 u94 94),Z2791,Z2791⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1316,Z5657,Z1316,Z1316⟩,⟨Z2241,Z6738,Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u12 Z577 12),Z5102,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1492,Z6050,Z1492,Z1492⟩,⟨Z2358,Z6974,Z2358,Z2358⟩,⟨(R u122 Z3215 122),Z7754,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5264 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u97 97),(R (R Z6266 u40 40) u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2544 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3465,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R (R Z5309 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6422 u40 40) u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2635 113),Z7222,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3697,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R (R Z5408 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2086 42),Z6588,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z2847 127),(R Z7389 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,Z5784,Z1371,Z1371⟩,⟨(R u12 Z2261 12),Z6824,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3091,(R (R Z7668 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z646 79),Z5167,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,(R Z6092 u116 116),Z1553,Z1553⟩,⟨Z2390,Z7012,Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R (R Z5332 u22 22) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨Z1917,(R (R Z6465 u40 40) u104 104),Z1917,Z1917⟩,⟨(R u49 Z2705 49),(R (R Z7250 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3749,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1256 u17 17),Z5521,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u42 Z2143 42),(R (R Z6638 u40 40) u104 104),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2912,(R (R Z7469 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨Z465,Z4855,Z465,Z465⟩,⟨(R u12 Z1400 12),Z5960,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2317,(R (R Z6863 u40 40) u104 104),Z2317,Z2317⟩,⟨(R u63 Z3126 63),(R Z7695 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z690,(R (R (R (R Z5203 u20 20) u22 22) u84 84) u86 86),Z690,Z690⟩,⟨(R u88 Z1650 88),(R Z6158 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2454,Z7048,Z2454,Z2454⟩,⟨(R u63 Z3274 63),Z7833,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5358 u22 22) u86 86),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1944,(R Z6510 u94 94),Z1944,Z1944⟩,⟨Z2753,(R (R Z7276 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z302 15),Z3800,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1289,Z5554,Z1289,Z1289⟩,⟨Z2218,(R Z6678 u116 116),Z2218,Z2218⟩,⟨(R u122 Z3002 122),Z7592,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5075 u22 22) u86 86),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6006,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2345,Z6907,Z2345,Z2345⟩,⟨Z3186,(R (R Z7734 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5237 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1789 u33 33),Z6210,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2515 49),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3642,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1075 u81 81),(R (R Z5378 u22 22) u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z1976 u104 104),Z6548,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2801 u86 86),Z7341,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z353,Z3860,Z353,Z353⟩,⟨(R u122 Z1323 122),Z5694,(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨(R u42 Z2245 42),Z6746,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3037 63),(R (R Z7640 u94 94) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u12 Z582 12),Z5110,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R Z1496 u94 94),(R Z6060 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2362,(R Z6982 u94 94),Z2362,Z2362⟩,⟨(R u63 Z3232 63),Z7759,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5273 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,Z6276,Z1821,Z1821⟩,⟨(R u49 Z2551 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R (R Z5280 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1832,Z6314,Z1832,Z1832⟩,⟨(R u122 (R u113 Z2576 113) 122),Z7163,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u1 Z199 1),Z3651,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),(R (R Z5384 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2002 u40 40),Z6564,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,(R Z7351 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3868,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u122 Z1334 122),Z5722,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2250,Z6762,Z2250,Z2250⟩,⟨(R u127 Z3056 127),Z7646,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z590 12),Z5139,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1506,(R (R Z6073 u40 40) u104 104),Z1506,Z1506⟩,⟨(R u42 Z2367 42),(R Z6990 u94 94),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3241 63),(R Z7766 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R (R Z5316 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1887,Z6432,Z1887,Z1887⟩,⟨Z2655,Z7234,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z238 65),Z3707,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5415 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2121,(R (R Z6604 u40 40) u104 104),Z2121,Z2121⟩,⟨Z2859,(R Z7435 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4770 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,Z5810,Z1382,Z1382⟩,⟨Z2285,(R Z6835 u94 94),Z2285,Z2285⟩,⟨(R Z3097 u58 58),Z7674,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u79 Z658 79),Z5186,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6108,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2399 u106 106),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3263 127),Z7813,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z88,Z3553,Z88,Z88⟩,⟨Z917,(R (R Z5338 u22 22) u86 86),Z917,Z917⟩,⟨(R Z1923 u97 97),Z6472,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2724,Z7255,Z2724,Z2724⟩⟩,⟨⟨Z284,Z3761,Z284,Z284⟩,⟨Z1262,Z5533,Z1262,Z1262⟩,⟨(R u42 Z2154 42),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7479,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z5061 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u12 Z1410 12),Z5978,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2328,Z6869,Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z7710 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z697,(R (R Z5211 u20 20) u84 84),Z697,Z697⟩,⟨Z1751,Z6188,Z1751,Z1751⟩,⟨(R Z2479 u40 40),(R (R Z7075 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1043,(R (R Z5364 u22 22) u86 86),Z1043,Z1043⟩,⟨Z1959,(R Z6520 u94 94),Z1959,Z1959⟩,⟨(R Z2777 u22 22),Z7285,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3816,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1296,Z5587,Z1296,Z1296⟩,⟨Z2229,Z6719,Z2229,Z2229⟩,⟨(R u122 Z3013 122),(R (R Z7613 u40 40) u104 104),(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5082 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1455,(R Z6018 u116 116),Z1455,Z1455⟩,⟨Z2351,Z6915,Z2351,Z2351⟩,⟨(R Z3200 u58 58),Z7744,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5246 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1799,Z6220,Z1799,Z1799⟩,⟨(R u113 Z2527 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 (R u12 Z759 12) 15),(R (R Z5284 u20 20) u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1846,Z6404,Z1846,Z1846⟩,⟨(R u49 Z2596 49),(R Z7170 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3670,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1161 88),(R (R Z5388 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),(R (R Z6576 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2820 63),Z7365,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3879,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1345,Z5751,Z1345,Z1345⟩,⟨(R u42 Z2254 42),(R (R Z6786 u40 40) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3063 127),Z7650,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z620 15),Z5152,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1513,Z6078,Z1513,Z1513⟩,⟨Z2377,Z6997,Z2377,Z2377⟩,⟨(R u127 Z3250 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z810 u76 76),(R (R Z5325 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1896 u33 33),(R Z6450 u94 94),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R Z2669 u20 20),(R Z7239 u94 94),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z249,Z3718,Z249,Z249⟩,⟨Z1236,Z5463,Z1236,Z1236⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z6629 u40 40) u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7448,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4786 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z5828,Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6845 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u122 Z3109 122),(R Z7685 u116 116),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z671,(R (R (R (R Z5195 u20 20) u22 22) u84 84) u86 86),Z671,Z671⟩,⟨Z1606,Z6132,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7029,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7821 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z5343 u22 22) u86 86),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1931,(R Z6494 u94 94),Z1931,Z1931⟩,⟨(R u113 Z2733 113),(R (R Z7265 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3765,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1268,Z5540,Z1268,Z1268⟩,⟨Z2189,(R (R Z6648 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u113 Z2953 113),(R (R Z7571 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5065 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1424,Z5990,Z1424,Z1424⟩,⟨Z2338,Z6876,Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,(R (R Z5223 u20 20) u84 84),Z708,Z708⟩,⟨(R (R Z1762 u97 97) u106 106),Z6196,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R Z2502 u104 104),(R Z7104 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3619,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1063,(R (R Z5370 u22 22) u86 86),Z1063,Z1063⟩,⟨Z1969,Z6538,Z1969,Z1969⟩,⟨Z2782,(R (R Z7300 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u79 Z335 79),Z3828,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1305,Z5607,Z1305,Z1305⟩,⟨Z2237,Z6727,Z2237,Z2237⟩,⟨(R u122 (R Z3017 u106 106) 122),Z7619,(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5086 u22 22) u86 86),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1471,Z6036,Z1471,Z1471⟩,⟨(R u42 Z2355 42),(R (R Z6964 u40 40) u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u122 Z3209 122),(R (R Z7750 u40 40) u104 104),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5258 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u97 97),Z6256,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7134 u116 116),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 (R u12 Z763 12) 15),(R (R Z5303 u20 20) u84 84),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6414,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2632 113),(R (R Z7195 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z218,Z3684,Z218,Z218⟩,⟨Z1181,(R (R Z5404 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2029,Z6584,Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R (R Z7379 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1366,Z5777,Z1366,Z1366⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z6818 u94 94),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z3080,(R (R Z7660 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z634 15),Z5161,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1522 u22 22),Z6086,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2384,(R Z7006 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R (R Z7797 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R (R Z5329 u22 22) u86 86),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨Z1906,Z6458,Z1906,Z1906⟩,⟨(R Z2673 u20 20),(R (R Z7245 u94 94) u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R Z268 u22 22),Z3735,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1248,Z5512,Z1248,Z1248⟩,⟨(R u42 Z2138 42),(R (R Z6634 u40 40) u104 104),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u88 Z2889 88),(R Z7458 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z455,(R (R Z4795 u22 22) u86 86),Z455,Z455⟩,⟨Z1394,Z5879,Z1394,Z1394⟩,⟨Z2300,(R Z6853 u116 116),Z2300,Z2300⟩,⟨(R Z3122 u116 116),(R Z7692 u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z683,(R (R (R (R Z5199 u20 20) u22 22) u84 84) u86 86),Z683,Z683⟩,⟨(R Z1630 u24 24),(R (R Z6143 u40 40) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7043,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z961,(R (R Z5353 u22 22) u86 86),Z961,Z961⟩,⟨Z1941,(R (R (R Z6506 u40 40) u94 94) u104 104),Z1941,Z1941⟩,⟨(R u113 Z2744 113),(R (R Z7273 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3794,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1286 u81 81),Z5546,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2212,(R Z6662 u116 116),Z2212,Z2212⟩,⟨(R u122 Z2992 122),(R Z7583 u94 94),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5071 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1443 u76 76),(R (R Z6002 u40 40) u104 104),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2342,(R (R Z6894 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R Z7723 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5230 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1786 u33 33),(R (R Z6206 u40 40) u104 104),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2509 49),Z7112,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3635,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5374 u22 22) u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1973 u104 104),(R (R Z6543 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2793,Z7333,Z2793,Z2793⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1317,Z5659,Z1317,Z1317⟩,⟨Z2242,(R (R Z6741 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u63 Z3025 63),(R Z7637 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u12 Z579 12),Z5104,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1493,Z6052,Z1493,Z1493⟩,⟨(R u42 Z2359 42),(R (R Z6975 u40 40) u104 104),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3217,Z7755,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5266 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1817 u97 97),(R (R Z6267 u40 40) u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2545 49),(R (R Z7153 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3467,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R (R Z5311 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z6423 u40 40) u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2636 113),(R Z7227 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3699,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1228 88),(R (R Z5411 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2089 42),(R Z6590 u116 116),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z2849 127),(R Z7423 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4751 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1375,Z5785,Z1375,Z1375⟩,⟨(R u12 Z2262 12),(R Z6826 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3092 u58 58),(R (R Z7669 u40 40) u104 104),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u79 Z647 79),Z5168,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6094,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2394,Z7014,Z2394,Z2394⟩,⟨(R u127 Z3258 127),(R (R Z7801 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3539,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z912 u81 81) u84 84) u86 86),(R (R Z5334 u22 22) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨(R Z1918 u97 97),(R (R Z6466 u40 40) u104 104),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u49 Z2706 49),Z7251,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3756,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1257 u17 17),Z5522,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u42 Z2145 42),(R (R Z6639 u40 40) u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u49 Z2927 49),(R (R Z7470 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R (R Z5057 u20 20) u22 22) u84 84) u86 86),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1401,Z5962,Z1401,Z1401⟩,⟨Z2318,(R (R Z6864 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z691,(R (R (R (R Z5204 u20 20) u22 22) u84 84) u86 86),Z691,Z691⟩,⟨(R Z1655 u94 94),Z6172,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2475 u40 40),Z7049,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3291 127),Z7835,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5359 u22 22) u86 86),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1955,(R Z6512 u94 94),Z1955,Z1955⟩,⟨Z2755,Z7278,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z308 15),Z3809,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1290,Z5555,Z1290,Z1290⟩,⟨Z2219,Z6684,Z2219,Z2219⟩,⟨(R u122 Z3004 122),Z7593,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5076 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z6007,Z1447,Z1447⟩,⟨Z2347,Z6908,Z2347,Z2347⟩,⟨Z3192,Z7736,Z3192,Z3192⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5238 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1791 u33 33),Z6212,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2518 49),(R Z7122 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3323⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3644,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5379 u22 22) u86 86),Z1129,Z1129⟩,⟨Z1977,Z6552,Z1977,Z1977⟩,⟨(R Z2802 u86 86),(R Z7343 u94 94),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨(R u122 Z1324 122),Z5704,(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6752,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u127 Z3045 127),(R Z7641 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u12 Z585 12),Z5111,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1497 u94 94),Z6062,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2363,(R Z6983 u94 94),Z2363,Z2363⟩,⟨(R u63 Z3233 63),(R Z7760 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5274 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,Z6280,Z1822,Z1822⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7158,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3397⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40119 ok40119)
