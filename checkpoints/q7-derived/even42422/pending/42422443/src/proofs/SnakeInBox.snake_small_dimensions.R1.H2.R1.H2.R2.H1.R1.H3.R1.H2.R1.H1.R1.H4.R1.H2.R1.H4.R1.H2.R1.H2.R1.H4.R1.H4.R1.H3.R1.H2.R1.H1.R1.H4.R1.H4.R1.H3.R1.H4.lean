import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s24741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752580083736) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 1080977167783411740) (lf 1400995) (lf 1400995)) (node (lf 133605092909203) (lf 1062954526560845862) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 9002812830075578630164) (lf 2007157) (lf 2007157))) (node (node (lf 9731907717) (lf 117658683621434) (lf 9731907717) (lf 9731907717)) (node (lf 855780147877691534) (lf 954876376337989696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 111057050402890) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 8707773020082839044132) (lf 1056863) (lf 1056863))) (node (node (lf 1543675923) (lf 684626316519211024) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 1117024657305698416) (lf 3825655833) (lf 3825655833)) (node (lf 1876163) (lf 6789140484234552836104) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 990902974870536240) (lf 3522847) (lf 3522847))) (node (node (lf 12416393353) (lf 1116976278524887064) (lf 12416393353) (lf 12416393353)) (node (lf 1053955576127045770) (lf 1098955282677751820) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 6789149493632830849036) (lf 15772246187) (lf 15772246187)) (node (lf 3318163) (lf 9003002010946742485066) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 100066497314844) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 1008901980485533742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327672045589) (lf 120959097602096) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 909808493958610964) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 131952334995520) (lf 13624369291) (lf 13624369291)) (node (lf 11289920813158002606098) (lf 119855089664064) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 122610311200848) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 891803990382477350) (lf 1958111) (lf 1958111))) (node (node (lf 15944596496389) (lf 9150368766067990708240) (lf 15944596496389) (lf 15944596496389)) (node (lf 516151) (lf 738665112055087112) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 74772159791112) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 1099008059235991600) (lf 3359035) (lf 3359035))) (node (node (lf 10478164980977407000588) (lf 1008889885857628184) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7315628113) (lf 1098959680724262932) (lf 7315628113) (lf 7315628113)) (node (lf 7449927727) (lf 8560117989505461846028) (lf 7449927727) (lf 7449927727)) (node (lf 3441009) (lf 9003074085033454960744) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000343173) (lf 10939760668) (lf 10000343173) (lf 10000343173)) (node (lf 7046897701) (lf 8855446057362144362542) (lf 7046897701) (lf 7046897701)) (node (lf 134705007206549) (lf 891813887665029176) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950943288) (lf 7453232293481722200100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301723147) (lf 1080980471888609364) (lf 5301723147) (lf 5301723147)) (node (lf 1515685) (lf 8265123242996786741326) (lf 1515685) (lf 1515685)) (node (lf 8389369885) (lf 1044956066809110620) (lf 8389369885) (lf 8389369885)) (node (lf 17249018081) (lf 909818389563260966) (lf 17249018081) (lf 17249018081))) (node (node (lf 3691192343) (lf 1116971880478670864) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 1004423672310235144) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 8707745983091911983112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293509) (lf 8560280143281303289912) (lf 3293509) (lf 3293509))) (node (node (lf 1826977) (lf 9150539907251877609496) (lf 1826977) (lf 1826977)) (node (lf 131405532717199) (lf 945846088077295652) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722499121) (lf 1062926485121794060) (lf 62129722499121) (lf 62129722499121)) (lf 3375485))) (node (node (node (lf 11208302727) (lf 1116988376039227438) (lf 11208302727) (lf 11208302727)) (node (lf 1400973) (lf 8265105215404137693238) (lf 1400973) (lf 1400973)) (node (lf 1843415) (lf 990899676537126980) (lf 1843415) (lf 1843415)) (node (lf 2056315) (lf 8707664933691781955620) (lf 2056315) (lf 2056315))) (node (node (lf 44533509398541) (lf 1117015865977405536) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957911) (lf 1117009264142909524) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 101160438923312) (lf 3326229) (lf 3326229))) (node (node (lf 10330320810210796666888) (lf 963849493416689680) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1630405) (lf 891789698409218060) (lf 1630405) (lf 1630405)) (node (lf 16712016103) (lf 6789068428839538032652) (lf 16712016103) (lf 16712016103)) (node (lf 3342673) (lf 8117513256112264724548) (lf 3342673) (lf 3342673))) (node (node (lf 4362346521) (lf 95665833492508) (lf 4362346521) (lf 4362346521)) (node (lf 62128917192721) (lf 1004403883113906214) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 8707601874500905631764) (lf 1990771) (lf 1990771)) (lf 878297594512916496)))) (node (node (node (node (lf 286739) (lf 107212584779800) (lf 286739) (lf 286739)) (node (lf 1351813) (lf 1080980466318344220) (lf 1351813) (lf 1351813)) (node (lf 8929188018558074372242) (lf 1062972119015325738) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724918087124272316500) (lf 7748461254658811691028) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1138699) (lf 136352529055802) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 1117005965339246656) (lf 4362477615) (lf 4362477615)) (node (lf 138003542139083) (lf 990902975072010314) (lf 138003542139083) (lf 138003542139083)) (node (lf 909407) (lf 1062939679261327396) (lf 909407) (lf 909407))) (node (node (lf 5570453523) (lf 963849490866077712) (lf 5570453523) (lf 5570453523)) (node (lf 8120705081) (lf 122606687084582) (lf 8120705081) (lf 8120705081)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 120952453726256) (lf 3326245) (lf 3326245))) (node (node (lf 6107144219) (lf 7822203197156533583896) (lf 6107144219) (lf 6107144219)) (node (lf 6241787979) (lf 105013292957716) (lf 6241787979) (lf 6241787979)) (node (lf 7584194667) (lf 828739301008605196) (lf 7584194667) (lf 7584194667)) (node (lf 3473761) (lf 1044956066809086032) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7158066364012550996100) (lf 4295254044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 1008901980485582894) (lf 2617548809) (lf 2617548809)) (node (lf 16443416787) (lf 127550328922160) (lf 16443416787) (lf 16443416787)) (node (lf 16712130791) (lf 990873288056635412) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957195) (lf 8322048064) (lf 1140957195) (lf 1140957195)) (node (lf 133602945163411) (lf 1117024657037197376) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389369947) (lf 129749620613200) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 1044926379994775590) (lf 2105473) (lf 2105473))) (node (node (lf 10182981044251920580612) (lf 9150404794865009737744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11806208975238511067168) (lf 74773166424072) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852564549) (lf 1098953083654111240) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 7748515317645549535288) (lf 3522875) (lf 3522875))) (node (node (lf 270351) (lf 1008889885857677336) (lf 270351) (lf 270351)) (node (lf 6241689613) (lf 105014366699556) (lf 6241689613) (lf 6241689613)) (node (lf 16175194343) (lf 8117450174931155845132) (lf 16175194343) (lf 16175194343)) (lf 3539313))) (node (node (node (lf 11074117765) (lf 95668450836526) (lf 11074117765) (lf 11074117765)) (node (lf 7046832137) (lf 1080959576402952238) (lf 7046832137) (lf 7046832137)) (node (lf 12618104422856248672278) (lf 1004418177973239864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 8707628904894762926116) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731956875) (lf 1008923977362178134) (lf 9731956875) (lf 9731956875)) (node (lf 16443187349) (lf 9150666037728258162766) (lf 16443187349) (lf 16443187349)) (node (lf 15034196186) (lf 1062972122370768988) (lf 15034196186) (lf 15034196186)) (node (lf 3187075) (lf 1044926379995037734) (lf 3187075) (lf 3187075))) (node (node (lf 10268893331) (lf 8043708236831480463376) (lf 10268893331) (lf 10268893331)) (node (lf 1026937276495052932) (lf 1099000913752653832) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 8707773004689676255240) (lf 16040927463) (lf 16040927463)) (node (lf 3227975) (lf 9003074058645175894072) (lf 3227975) (lf 3227975))) (node (node (lf 1826971) (lf 9150548914451132366872) (lf 1826971) (lf 1826971)) (node (lf 1071978770998050958) (lf 1004423674189283364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111225344864161882050265136) (lf 8560280119092047478796) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3506557))) (node (node (node (lf 11208417415) (lf 100066497347638) (lf 11208417415) (lf 11208417415)) (node (lf 1941669) (lf 8855446061760190873654) (lf 1941669) (lf 1941669)) (node (lf 16711868569) (lf 1044957722250641476) (lf 16711868569) (lf 16711868569)) (node (lf 16846315739) (lf 8707691955289546227748) (lf 16846315739) (lf 16846315739))) (node (node (lf 82209907429036952849072140) (lf 131954482577520) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 100617327796375) (lf 981902374833176662) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095471648) (lf 8707493781512778776584) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3473689) (lf 1062950674377408560) (lf 3473689) (lf 3473689))) (node (node (lf 10330428900450345582600) (lf 981863891926204432) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 15637995657) (lf 76972189941772) (lf 15637995657) (lf 15637995657)) (node (lf 1117024664621465828) (lf 8707529812508821061644) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293523) (lf 9003002007648207601732) (lf 3293523) (lf 3293523))) (node (node (lf 6510092321) (lf 1116992771199516700) (lf 6510092321) (lf 6510092321)) (node (lf 63227757764691) (lf 1004411579695415334) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255332403) (lf 7748380189865518874644) (lf 8255332403) (lf 8255332403)) (lf 927848735286345744)))) (node (node (node (node (lf 1204357) (lf 981891931351760920) (lf 1204357) (lf 1204357)) (node (lf 6912663591) (lf 1117010363385823260) (lf 6912663591) (lf 6912663591)) (node (lf 51132995625029) (lf 122608700391472) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662549) (lf 9002839851673342902292) (lf 16443662549) (lf 16443662549))) (node (node (lf 5033517067) (lf 116553870213155) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 1080980466318344256) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003407790235) (lf 1044957722653294666) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 8707854084876131860516) (lf 2105583) (lf 2105583))) (node (node (lf 14161191059) (lf 79173158928400) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 107764958093380) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 6789149491433807593480) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 990907372917112880) (lf 3359023) (lf 3359023))) (node (node (lf 119857170497674) (lf 783709906368053272) (lf 119857170497674) (lf 119857170497674)) (node (lf 7315480645) (lf 909808494965243924) (lf 7315480645) (lf 7315480645)) (node (lf 16175177957) (lf 990868890009862156) (lf 16175177957) (lf 16175177957)) (node (lf 3162467) (lf 1099005860212703312) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630585349) (lf 113262784528412) (lf 4630585349) (lf 4630585349)) (node (lf 7046832167) (lf 7896134300734210031662) (lf 7046832167) (lf 7046832167)) (node (lf 117112149942421) (lf 134148203995184) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 9002956945263654748180) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940491) (lf 1080977173353726030) (lf 9731940491) (lf 9731940491)) (node (lf 12416606357) (lf 8043735292514105196622) (lf 12416606357) (lf 12416606357)) (node (lf 68725987057749) (lf 990907373118521426) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067521) (lf 828753596270444582) (lf 8658067521) (lf 8658067521))) (node (node (lf 14295408787) (lf 1080943082922786832) (lf 14295408787) (lf 14295408787)) (node (lf 565315) (lf 1004411577682149384) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 8560117987306438590472) (lf 16443580645) (lf 16443580645)) (node (lf 3440961) (lf 9002893914660080746552) (lf 3440961) (lf 3440961))) (node (node (lf 778267) (lf 7822347312344609701912) (lf 778267) (lf 778267)) (node (lf 12249124504285802479628) (lf 882795693293994020) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040943791) (lf 9002902897670079692812) (lf 16040943791) (lf 16040943791)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 927837191689322542) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1080963973643763766) (lf 1400875) (lf 1400875)) (node (lf 14430134423) (lf 891820484734795844) (lf 14430134423) (lf 14430134423)) (node (lf 17249018101) (lf 909817289648767012) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745222795) (lf 117660831416406) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476094877844) (lf 9150548947436481200212) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 794719) (lf 1062977062656868447) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 93463857463338) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 7896161305839299887120) (lf 14429642899) (lf 14429642899)) (node (lf 12027664488512300269574) (lf 738667311078342668) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 1062924286098538504) (lf 16040911047) (lf 16040911047)) (node (lf 3391821) (lf 8560199085085080240196) (lf 3391821) (lf 3391821))) (node (node (lf 1826959) (lf 8855446045267516456984) (lf 1826959) (lf 1826959)) (node (lf 7583965263) (lf 1062939679261450276) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 9003074034455920082956) (lf 132507192107241) (lf 132507192107241)) (lf 3408255))) (node (node (node (lf 1122313) (lf 1080971125167358006) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 116553870213178) (lf 1433647) (lf 1433647)) (node (lf 1745049) (lf 1098986069003329604) (lf 1745049) (lf 1745049)) (node (lf 70926889558125) (lf 7748515306650433257508) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88520417976457) (lf 684626312492679184) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925158) (lf 9150666042126304673878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 7231790284410349322248) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473693) (lf 107757508788272) (lf 3473693) (lf 3473693))) (node (node (lf 12416393367) (lf 9150666003643397701648) (lf 12416393367) (lf 12416393367)) (node (lf 1908873) (lf 990868890211549196) (lf 1908873) (lf 1908873)) (node (lf 7449960491) (lf 6789140486433576091660) (lf 7449960491) (lf 7449960491)) (node (lf 3424599) (lf 945866977925791818) (lf 3424599) (lf 3424599))) (node (node (lf 123156108083344) (lf 116553870213148) (lf 123156108083344) (lf 123156108083344)) (node (lf 102158438020455122562727954) (lf 122606687223846) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 882786895388868628) (lf 16443662547) (lf 16443662547)) (lf 1080971122617221136)))) (node (node (node (node (lf 1204359) (lf 89620399226904) (lf 1204359) (lf 1204359)) (node (lf 127005875298439) (lf 1080987063388209180) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734814781461) (lf 122609103093808) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004498644) (lf 8117450179329202356244) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13624254603) (lf 119859854393408) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 1008923970718318656) (lf 62126769446929) (lf 62126769446929)) (node (lf 9224371956933029609626) (lf 1098989367538212938) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 9003074047650059616292) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 7822203192758487072784) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 129755190755423) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8929278100447367282850) (lf 8117315064743311228936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326259) (lf 1062970465587003440) (lf 3326259) (lf 3326259))) (node (node (lf 10477894764999764770828) (lf 8264961083723387158552) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7315480589) (lf 1004423673115541524) (lf 7315480589) (lf 7315480589)) (node (lf 7584211047) (lf 7231952416195958210572) (lf 7584211047) (lf 7584211047)) (node (lf 3342691) (lf 9003056058540317540434) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483200005) (lf 123156241842204) (lf 2483200005) (lf 2483200005)) (node (lf 3825606693) (lf 7896161322331974303790) (lf 3825606693) (lf 3825606693)) (node (lf 16443416773) (lf 1062972119552196658) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 9003074038853966594068) (lf 2039929) (lf 2039929))) (node (node (lf 1140973575) (lf 963886879429279828) (lf 1140973575) (lf 1140973575)) (node (lf 2007219) (lf 8265105228598277226574) (lf 2007219) (lf 2007219)) (node (lf 68725987057693) (lf 1062972121699680338) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 7748515307749944885286) (lf 8657969249) (lf 8657969249))) (node (node (lf 954846693886673028) (lf 954842291477413904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1614019) (lf 122604673957896) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 882780299124572168) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 990893079265935416) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 9150512885654113337368) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465358) (lf 1004413778584485924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 9002920912068589207564) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506553))) (node (node (node (lf 2617319431) (lf 1008901984982138926) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 8265069186607118663734) (lf 15771984011) (lf 15771984011)) (node (lf 9076798001593970114710) (lf 107758515519556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 1062939679261065252) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892968591) (lf 119859854671962) (lf 13892968591) (lf 13892968591)) (node (lf 65424767508531) (lf 9150593983432754987092) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843423) (lf 1099008066416705644) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 97861903990832) (lf 3490065) (lf 3490065))) (node (node (lf 7896026202252887867526) (lf 954842294161932304) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15503843527) (lf 105012756086796) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 8707854069482969071624) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 990899676335702084) (lf 3178833) (lf 3178833))) (node (node (lf 2214830097) (lf 1116976278794076184) (lf 2214830097) (lf 2214830097)) (node (lf 62127843434513) (lf 122606686961702) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124990184) (lf 7231862348601457147924) (lf 132507124990184) (lf 132507124990184)) (lf 878285499884830736))) (node (node (node (lf 84122371432583) (lf 10939269178) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049777679) (lf 8322023482) (lf 61026049777679) (lf 61026049777679)) (node (lf 2039961) (lf 1044943972181205062) (lf 2039961) (lf 2039961)) (node (lf 14020102025499227553884) (lf 9002893903664964468772) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 87970662170764) (lf 8043465042451602014224) (lf 87970662170764) (lf 87970662170764)) (node (lf 1515577) (lf 1008926171620704346) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 8707529810309797806088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 1062957271447273520) (lf 3408159) (lf 3408159))) (node (node (lf 12416393365) (lf 954846689523630104) (lf 12416393365) (lf 12416393365)) (node (lf 129207314800843) (lf 1044957718492545036) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 8117306059743079727116) (lf 15906726059) (lf 15906726059)) (node (lf 3440987) (lf 1098989367538090058) (lf 3440987) (lf 3440987))) (node (node (lf 352291) (lf 136347495432220) (lf 352291) (lf 352291)) (node (lf 120410819158163) (lf 1004423674323501094) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 1044916484390125588) (lf 16846315731) (lf 16846315731)) (lf 89620398440472))))) (node (node (node (node (node (lf 90117) (lf 878301993096364056) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 113258019799068) (lf 1466531) (lf 1466531)) (node (lf 133605361344659) (lf 1062972118746890278) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306159701) (lf 7231952420594004721684) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268778629) (lf 119859854393402) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176664260774) (lf 963883575726948416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 122609103142986) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007711) (lf 945846087204864036) (lf 1007711) (lf 1007711))) (node (node (lf 1812111379) (lf 783705503086903312) (lf 1812111379) (lf 1812111379)) (node (lf 8120639543) (lf 105012756471820) (lf 8120639543) (lf 8120639543)) (node (lf 1876131) (lf 7231862342004387381256) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 1044946171204288560) (lf 3178789) (lf 3178789))) (node (node (lf 6789122479188201341064) (lf 83571205439512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1053962173196812426) (lf 738671709124853780) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234301610) (lf 747674509326467084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375457) (lf 9003074068540780544074) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 107214597963804) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 927837185984954414) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 120952655151152) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 8707773011286746021908) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624500363) (lf 131954482479168) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 1080987063388209216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 127556167467088) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 91264834207782) (lf 1958079) (lf 1958079))) (node (node (lf 46731190542357) (lf 783705508321542160) (lf 46731190542357) (lf 46731190542357)) (node (lf 516143) (lf 860278797419986952) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 990866690986606600) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 9002956961756329164850) (lf 3391803) (lf 3391803))) (node (node (lf 10478164982626875768844) (lf 1116976278525132824) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6241787917) (lf 1099000914557960212) (lf 6241787917) (lf 6241787917)) (node (lf 7449731119) (lf 8707691942095406694412) (lf 7449731119) (lf 7449731119)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 13087244316) (lf 11074084997) (lf 11074084997)) (node (lf 7046733833) (lf 9150593962542034059310) (lf 7046733833) (lf 7046733833)) (node (lf 9003002017000365523092) (lf 1004411580903374904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515448) (lf 747687703466000420) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3154239495) (lf 1117009268907638868) (lf 3154239495) (lf 3154239495)) (node (lf 1515669) (lf 8855446074954330406990) (lf 1515669) (lf 1515669)) (node (lf 123709890978005) (lf 1044957723861254236) (lf 123709890978005) (lf 123709890978005)) (node (lf 17248952545) (lf 8560199068592405823526) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838675991) (lf 79173159223312) (lf 5838675991) (lf 5838675991)) (node (lf 11953940565910645915652) (lf 1044909887320743944) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 9002893888271801679880) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 8707854095871248138296) (lf 3342661) (lf 3342661))) (node (node (lf 1269911) (lf 8043744270026546003992) (lf 1269911) (lf 1269911)) (node (lf 131405532684431) (lf 1004418176631062564) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454063665) (lf 1098955282677628940) (lf 62129454063665) (lf 62129454063665)) (lf 3391869))) (node (node (node (lf 13355786375) (lf 1116999921649516590) (lf 13355786375) (lf 13355786375)) (node (lf 1941675) (lf 8855401025763917086774) (lf 1941675) (lf 1941675)) (node (lf 15101255833) (lf 1004423676336767044) (lf 15101255833) (lf 15101255833)) (node (lf 8389615707) (lf 7231952429390097743908) (lf 8389615707) (lf 8389615707))) (node (node (lf 44533509398537) (lf 123156242071648) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669491) (lf 8265123247394833252438) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695248) (lf 7453115184498247565320) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3375385) (lf 945857082320945200) (lf 3375385) (lf 3375385))) (node (node (lf 10330428900450345598996) (lf 8265123208911926280208) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13356277897) (lf 909832137485139980) (lf 13356277897) (lf 13356277897)) (node (lf 16175145189) (lf 7231790286609372577804) (lf 16175145189) (lf 16175145189)) (node (lf 3162451) (lf 9002956971651933814852) (lf 3162451) (lf 3162451))) (node (node (lf 6509830169) (lf 100059853537308) (lf 6509830169) (lf 6509830169)) (node (lf 12396716473473078771728) (lf 882810541465698342) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986913395) (lf 9002749779680795328532) (lf 7986913395) (lf 7986913395)) (lf 89619861815312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848735823216664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1876133) (lf 116556554731548) (lf 1876133) (lf 1876133)) (node (lf 8929206032956583854226) (lf 105015708942384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936101522781798484) (lf 8117396136133673811988) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2885787659) (lf 10939760698) (lf 2885787659) (lf 2885787659)) (node (lf 3288719377) (lf 113258019799104) (lf 3288719377) (lf 3288719377)) (node (lf 121510733373595) (lf 1004423676739420234) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 1098968476817162276) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10134659219) (lf 1008885487810871312) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 105014501302310) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 8707601867903835865096) (lf 1892515) (lf 1892515)) (node (lf 3424553) (lf 127550328799280) (lf 3424553) (lf 3424553))) (node (node (lf 6107389979) (lf 8264925054926368129048) (lf 6107389979) (lf 6107389979)) (node (lf 7315529803) (lf 122605479002132) (lf 7315529803) (lf 7315529803)) (node (lf 7584194661) (lf 882782497342357516) (lf 7584194661) (lf 7584194661)) (node (lf 3490145) (lf 1062970465587003472) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 10939269148) (lf 1089541) (lf 1089541)) (node (lf 7046750245) (lf 1080959575597252654) (lf 7046750245) (lf 7046750245)) (node (lf 14295916693) (lf 129755190755376) (lf 14295916693) (lf 14295916693)) (node (lf 16712130775) (lf 1098959680724140052) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957189) (lf 13087244352) (lf 1140957189) (lf 1140957189)) (node (lf 1089971177395601554) (lf 131949717749824) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241869853) (lf 129757338239056) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 1062940778772693030) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182981046450943836164) (lf 819734305340571664) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705568800) (lf 860288693024784392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 7231952413996934955016) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 8117450199120411656248) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 1080947480969347096) (lf 778273) (lf 778273)) (node (lf 7315431437) (lf 90166329212964) (lf 7315431437) (lf 7315431437)) (node (lf 16175194319) (lf 8560172032700990390284) (lf 16175194319) (lf 16175194319)) (lf 3178869))) (node (node (node (lf 13221601413) (lf 107214061125678) (lf 13221601413) (lf 13221601413)) (node (lf 7046897673) (lf 1116988373421981742) (lf 7046897673) (lf 7046897673)) (node (lf 12618104422856248573974) (lf 990893079467360312) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 801730896981262372) (lf 16712130793) (lf 16712130793))) (node (node (lf 9731956871) (lf 1080981571400237142) (lf 9731956871) (lf 9731956871)) (node (lf 1351829) (lf 8043744303011894837332) (lf 1351829) (lf 1351829)) (node (lf 14832845012) (lf 1098999263142862940) (lf 14832845012) (lf 14832845012)) (node (lf 3219847) (lf 1062940778772955174) (lf 3219847) (lf 3219847))) (node (node (lf 10268893319) (lf 8265069165716397735952) (lf 10268893319) (lf 10268893319)) (node (lf 1630279) (lf 666609717040283660) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 945830694042075144) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 9002902928456405270596) (lf 3260743) (lf 3260743))) (node (node (lf 1237135) (lf 963853891463200792) (lf 1237135) (lf 1237135)) (node (lf 1071978770998018190) (lf 1044940127917113380) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279995991998988336) (lf 8707854071681992327180) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539325))) (node (node (node (lf 13355901063) (lf 107214598045750) (lf 13355901063) (lf 13355901063)) (node (lf 15906152589) (lf 9150593966940080570422) (lf 15906152589) (lf 15906152589)) (node (lf 1843413) (lf 1062957277017636932) (lf 1843413) (lf 1843413)) (node (lf 16846250203) (lf 9002839860469435924516) (lf 16846250203) (lf 16846250203))) (node (node (lf 82209907429036952849072136) (lf 136352529088632) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968418983) (lf 8855446079352376918102) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450596896) (lf 6051198663690790535176) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490073) (lf 1098979471933243440) (lf 3490073) (lf 3490073))) (node (node (lf 10268893333) (lf 8855446040869469945872) (lf 10268893333) (lf 10268893333)) (node (lf 1908933) (lf 122604942393356) (lf 1908933) (lf 1908933)) (node (lf 1925227) (lf 9002677717688710758412) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 8707908145663846449220) (lf 3342675) (lf 3342675))) (node (node (lf 10805780625) (lf 100063880069148) (lf 10805780625) (lf 10805780625)) (node (lf 47834460741651) (lf 909832139229970470) (lf 47834460741651) (lf 47834460741651)) (node (lf 7718199347) (lf 8117315071340380995604) (lf 7718199347) (lf 7718199347)) (lf 954870333050617872)))) (node (node (node (node (lf 1335429) (lf 1008913529116033048) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 117656066375708) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327672045651) (lf 122608834625584) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 7453367392674450538516) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9597722763) (lf 116553870237760) (lf 9597722763) (lf 9597722763)) (node (lf 4362477585) (lf 1117009263874179136) (lf 4362477585) (lf 4362477585)) (node (lf 9224371956933029675210) (lf 1062960575552520266) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 9003001990056021557284) (lf 2105567) (lf 2105567))) (node (node (lf 12013723795) (lf 783705503892357136) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 111063492976714) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 7231871349203642138632) (lf 1990851) (lf 1990851)) (node (lf 3440943) (lf 1044950569250865200) (lf 3440943) (lf 3440943))) (node (node (lf 51129237069845) (lf 819738699360550936) (lf 51129237069845) (lf 51129237069845)) (node (lf 5033730061) (lf 1004413777510744084) (lf 5033730061) (lf 5033730061)) (node (lf 131957302051044) (lf 1044912086343614476) (lf 131957302051044) (lf 131957302051044)) (node (lf 3195235) (lf 1099008059235991632) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1409392645) (lf 116561319460892) (lf 1409392645) (lf 1409392645)) (node (lf 3825524745) (lf 8265069182209072152622) (lf 3825524745) (lf 3825524745)) (node (lf 14832804037) (lf 882803389875388466) (lf 14832804037) (lf 14832804037)) (node (lf 16577781975) (lf 8560280123490093989908) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940485) (lf 1117005970372755534) (lf 9731940485) (lf 9731940485)) (node (lf 16443187379) (lf 8265096221399022469198) (lf 16443187379) (lf 16443187379)) (node (lf 53332555767837) (lf 1004423677276291154) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034801) (lf 8560118003799113007142) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268876933) (lf 1116971880478621712) (lf 10268876933) (lf 10268876933)) (node (lf 581699) (lf 909832137216704520) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 8707691939896383438856) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 909828285167910968) (lf 3473729) (lf 3473729))) (node (node (lf 188431) (lf 7896134288639582126104) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 891802892548751396) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 909804095912099852) (lf 16040911055) (lf 16040911055)) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 954858789453594670) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736874783047434250) (lf 1116992771199598646) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577650887) (lf 909834889686761540) (lf 16577650887) (lf 16577650887)) (node (lf 16712114409) (lf 90165322580004) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892706443) (lf 1008926174237950042) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 963886876812034132) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 1062977070374420584) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 801734197529428010) (lf 3326211) (lf 3326211))) (node (node (lf 12282159239) (lf 8265096187314162008080) (lf 12282159239) (lf 12282159239)) (node (lf 12027736546106338197510) (lf 1004392886252634124) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 1098953083654373384) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 8707773037675025088580) (lf 3359055) (lf 3359055))) (node (node (lf 8191210140627507527822) (lf 9150593950447406153752) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436465169) (lf 1098968476817285156) (lf 5436465169) (lf 5436465169)) (node (lf 141303419347177) (lf 6125057704176870785044) (lf 141303419347177) (lf 141303419347177)) (lf 3506559))) (node (node (node (lf 1140924423) (lf 1116999922186387510) (lf 1140924423) (lf 1140924423)) (node (lf 61026184060971) (lf 123151745286202) (lf 61026184060971) (lf 61026184060971)) (node (lf 2040033) (lf 1099000917779185732) (lf 2040033) (lf 2040033)) (node (lf 68727329366109) (lf 8117450188125295378468) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 720655664502898824) (lf 7600743184681767469072) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 1080981566635507798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 666607517010395144) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 945863679390810160) (lf 3490077) (lf 3490077))) (node (node (lf 10805780629) (lf 1080943083728535568) (lf 10805780629) (lf 10805780629)) (node (lf 127556637982856) (lf 1004423672578670604) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040960235) (lf 7231862344203410636812) (lf 16040960235) (lf 16040960235)) (node (lf 3490135) (lf 990902974870585418) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 117653516058652) (lf 1335331) (lf 1335331)) (node (lf 102158438020456222074355730) (lf 945860936248999974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 81369229557780) (lf 16443662515) (lf 16443662515)) (lf 1116999919636250640)))) (node (node (node (node (lf 1335431) (lf 107212585271320) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 1117015860944044060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327135158293) (lf 5369225264) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 8560172037099036901396) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476787339) (lf 123151745286179) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1080981565829988416) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 115455096930384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 801731996492890150) (lf 2056383) (lf 2056383))) (node (node (lf 14161436819) (lf 7895990169053459496976) (lf 14161436819) (lf 14161436819)) (node (lf 1564735) (lf 630578720997998600) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 1098999263142838320) (lf 3359031) (lf 3359031))) (node (node (lf 85837127537679366701088780) (lf 8855256894083166552088) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6241787973) (lf 1044916484390510612) (lf 6241787973) (lf 6241787973)) (node (lf 7584211023) (lf 7453313345080875483148) (lf 7584211023) (lf 7584211023)) (node (lf 3178857) (lf 8707908158857985982556) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630683653) (lf 123158389325852) (lf 4630683653) (lf 4630683653)) (node (lf 3288637449) (lf 8265096203806836424750) (lf 3288637449) (lf 3288637449)) (node (lf 14295802005) (lf 882810542673657912) (lf 14295802005) (lf 14295802005)) (node (lf 66528440393785) (lf 747687701318516772) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3154255887) (lf 981901280086278228) (lf 3154255887) (lf 3154255887)) (node (lf 12013838485) (lf 8855401038958056620110) (lf 12013838485) (lf 12013838485)) (node (lf 8389369941) (lf 1098993765584724050) (lf 8389369941) (lf 8389369941)) (node (lf 8657969217) (lf 8560172046994641551398) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237015) (lf 963849490866372624) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 945830694914506760) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 7748515291257270468616) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 1044936275599687736) (lf 3178821) (lf 3178821))) (node (node (lf 1319063) (lf 7896161310237346398232) (lf 1319063) (lf 1319063)) (node (lf 100949364644899552838074382) (lf 105014366961700) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 945832893065330700) (lf 62129856946281) (lf 62129856946281)) (lf 3539321))) (node (node (node (lf 4764803079) (lf 1008913530592428078) (lf 4764803079) (lf 4764803079)) (node (lf 1053937981793255562) (lf 8265096208204882935862) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101255893) (lf 122608700489796) (lf 15101255893) (lf 15101255893)) (node (lf 17249018041) (lf 1098968476816900132) (lf 17249018041) (lf 17249018041))) (node (node (lf 1187857) (lf 1080987066810892384) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1008922873085821012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 6051162634893771505672) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 990889780730806320) (lf 3522833) (lf 3522833))) (node (node (lf 1253401) (lf 8265105194513416765456) (lf 1253401) (lf 1253401)) (node (lf 13893165191) (lf 860288693293219852) (lf 13893165191) (lf 13893165191)) (node (lf 8121098345) (lf 8707908112678497615880) (lf 8121098345) (lf 8121098345)) (node (lf 3211601) (lf 1044942872669454404) (lf 3211601) (lf 3211601))) (node (node (lf 4362346525) (lf 95661806960668) (lf 4362346525) (lf 4362346525)) (node (lf 7584096337) (lf 860285396503117862) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541484) (lf 738671708118220820) (lf 140753663541484) (lf 140753663541484)) (lf 89619861569552))) (node (node (node (lf 9731907719) (lf 13086752826) (lf 9731907719) (lf 9731907719)) (node (lf 91277957943850287122137102) (lf 1008922871206674490) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1117015867253227672) (lf 1062958370959122502) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 14020102025498824900700) (lf 909817290051633188) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 87970662170760) (lf 8264825971336519286800) (lf 87970662170760) (lf 87970662170760)) (node (lf 4362543159) (lf 9150666047623862812768) (lf 4362543159) (lf 4362543159)) (node (lf 1892581) (lf 9002677715489687502856) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1098986069003108400) (lf 3440927) (lf 3440927))) (node (node (lf 101715631349897) (lf 963853888912588824) (lf 101715631349897) (lf 101715631349897)) (node (lf 120410416439435) (lf 1062954524816015372) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 8560027917512914272268) (lf 16040943819) (lf 16040943819)) (node (lf 3473755) (lf 9002956974950468698186) (lf 3473755) (lf 3473755))) (node (node (lf 417827) (lf 8322023452) (lf 417827) (lf 417827)) (node (lf 133604958691475) (lf 1044940128051331110) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315699) (lf 1062930883168043028) (lf 16846315699) (lf 16846315699)) (lf 107212584484888))))) (node (node (node (node (node (lf 155653) (lf 89620398686232) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 963886874261880860) (lf 1351717) (lf 1351717)) (node (lf 8929206034056162730178) (lf 1098983323579875366) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867109) (lf 7453313349478921994260) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268844169) (lf 123158389325882) (lf 10268844169) (lf 10268844169)) (node (lf 1071961176664260750) (lf 1008919572671742016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439179) (lf 945866978798223434) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 990882084149657636) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 79169132396560) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 105013293342740) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 738665111048454152) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1062960569982206000) (lf 3260709) (lf 3260709))) (node (node (lf 1269787) (lf 783709902341521432) (lf 1269787) (lf 1269787)) (node (lf 8634058124478159274122) (lf 1004392886789505044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 8560036924712169029644) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 1062964968028782672) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 10939219996) (lf 1335443) (lf 1335443)) (node (lf 3288653861) (lf 954858784151830574) (lf 3288653861) (lf 3288653861)) (node (lf 14832804051) (lf 122610311200816) (lf 14832804051) (lf 14832804051)) (node (lf 7986667575) (lf 9002920916466635718676) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 136352529055808) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 1117015860944044096) (lf 12282388627) (lf 12282388627)) (node (lf 6241869909) (lf 127550328922192) (lf 6241869909) (lf 6241869909)) (node (lf 1827007) (lf 945847186716229670) (lf 1827007) (lf 1827007))) (node (node (lf 10182728842672787832836) (lf 819734301314039824) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564855) (lf 1004393985495842824) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1044909887320358920) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 7453367412465659838520) (lf 3440955) (lf 3440955))) (node (node (lf 270363) (lf 927825091357048856) (lf 270363) (lf 270363)) (node (lf 7315529741) (lf 860278799299035172) (lf 7315529741) (lf 7315529741)) (node (lf 110620845065368920025317422) (lf 7453367388276404027404) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 819750800632234030) (lf 13221568645) (lf 13221568645)) (node (lf 3825606665) (lf 1008901982364893230) (lf 3825606665) (lf 3825606665)) (node (lf 1761367) (lf 105015709139000) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 8117315080136474017828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5301723143) (lf 116561319788628) (lf 5301723143) (lf 5301723143)) (node (lf 2007225) (lf 9150593980134220103758) (lf 2007225) (lf 2007225)) (node (lf 123160135155924) (lf 1062970471157170268) (lf 123160135155924) (lf 123160135155924)) (node (lf 141303889133792) (lf 8707773021182350671910) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 5838659603) (lf 7822347307946563190800) (lf 5838659603) (lf 5838659603)) (node (lf 15369674949) (lf 1062924286098661384) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 909801896888844296) (lf 7047274567) (lf 7047274567)) (node (lf 3162439) (lf 9003002001051137835064) (lf 3162439) (lf 3162439))) (node (node (lf 1269903) (lf 8265105198911463276568) (lf 1269903) (lf 1269903)) (node (lf 1071978770998051014) (lf 990896932388569124) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225898279995991999184976) (lf 8117513225325939146764) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 95668451377198) (lf 11208351879) (lf 11208351879)) (node (lf 15906201741) (lf 963870384137617462) (lf 15906201741) (lf 15906201741)) (node (lf 2040023) (lf 1044942878508122180) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 828752496758816804) (lf 8389615675) (lf 8389615675))) (node (node (lf 82208726765350394861289480) (lf 123158389555296) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107859607) (lf 8855419057754612645974) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600452128) (lf 630578719991365640) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408153) (lf 990893079265738800) (lf 3408153) (lf 3408153))) (node (node (lf 10330428896601853558792) (lf 8855419019271705673744) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1908935) (lf 909804096918732812) (lf 1908935) (lf 1908935)) (node (lf 16712016101) (lf 7453151215494289850380) (lf 16712016101) (lf 16712016101)) (node (lf 3195219) (lf 8560280149878373056580) (lf 3195219) (lf 3195219))) (node (node (lf 4362346513) (lf 963870381587218460) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 882796792805621798) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 747678905225494548) (lf 7852679251) (lf 7852679251)) (lf 89619861864464)))) (node (node (node (node (lf 1106053) (lf 963859940656201752) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1008923970718318620) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 107764957872176) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 8560117993903508357140) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5033271307) (lf 13087244346) (lf 5033271307) (lf 5033271307)) (node (lf 7583703087) (lf 963886874261880896) (lf 7583703087) (lf 7583703087)) (node (lf 138003542139035) (lf 1044946177043005514) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105595) (lf 9002956954059747770404) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 1080943082922541072) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 105015306608690) (lf 8120639513) (lf 8120639513)) (node (lf 1990891) (lf 9002749773083725561864) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 129749620490288) (lf 3309867) (lf 3309867))) (node (node (lf 14698111123) (lf 8855220865286147522584) (lf 14698111123) (lf 14698111123)) (node (lf 5436432397) (lf 882786897200971796) (lf 5436432397) (lf 5436432397)) (node (lf 8389533805) (lf 909804095509233676) (lf 8389533805) (lf 8389533805)) (node (lf 3514795) (lf 1098999263142838352) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 4496818204) (lf 1409359877) (lf 1409359877)) (node (lf 3825606695) (lf 1116988373153087534) (lf 3825606695) (lf 3825606695)) (node (lf 121510330785989) (lf 129749620613168) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130743) (lf 8117513229723985657876) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946296333) (lf 954876383787122766) (lf 1946296333) (lf 1946296333)) (node (lf 1515699) (lf 136347764326464) (lf 1515699) (lf 1515699)) (node (lf 68725718605853) (lf 134148203995216) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 1098969576328527910) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182981046451145187332) (lf 79169132642320) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11806492703664705503264) (lf 882780300131205128) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 6778560549) (lf 828737103596027912) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 8560172056890246201400) (lf 3375425) (lf 3375425))) (node (node (lf 221207) (lf 1116976278525181976) (lf 221207) (lf 221207)) (node (lf 7315628045) (lf 860288694903832612) (lf 7315628045) (lf 7315628045)) (node (lf 16175194287) (lf 8707745985290935238668) (lf 16175194287) (lf 16175194287)) (lf 3277173))) (node (node (node (lf 11074183301) (lf 95668450885678) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786848202788) (lf 954863182198341686) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 14430134471) (lf 1044940129259290680) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 828752495148138532) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745239183) (lf 1117010368419266646) (lf 11745239183) (lf 11745239183)) (node (lf 2007205) (lf 8265105231896812109908) (lf 2007205) (lf 2007205)) (node (lf 15034196180) (lf 1099000919389798492) (lf 15034196180) (lf 15034196180)) (node (lf 3260675) (lf 9002956955159259398182) (lf 3260675) (lf 3260675))) (node (node (lf 12282175639) (lf 8855364976076177129488) (lf 12282175639) (lf 12282175639)) (node (lf 56630687948871) (lf 1004384090159480844) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 990866690986868744) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 909834882237677636) (lf 3293511) (lf 3293511))) (node (node (lf 1826967) (lf 8265123213309972791320) (lf 1826967) (lf 1826967)) (node (lf 8781650092016033906830) (lf 1044925280483532836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991730552880) (lf 9003001976861882023948) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 963877534855512118) (lf 13356032135) (lf 13356032135)) (node (lf 1941645) (lf 9150666024534118629430) (lf 1941645) (lf 1941645)) (node (lf 15101239449) (lf 1062957271447494724) (lf 15101239449) (lf 15101239449)) (node (lf 138004951548122) (lf 7453367401470543560740) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 82209907429036952849055752) (lf 684626310076760080) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135801968320663) (lf 9150593984532266614870) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821469) (lf 666607514862911496) (lf 17248821469) (lf 17248821469)) (node (lf 3375389) (lf 891820483057057840) (lf 3375389) (lf 3375389))) (node (node (lf 101715094462601) (lf 9150593946049359642640) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613961) (lf 945832893937762316) (lf 1613961) (lf 1613961)) (node (lf 7449976939) (lf 6125057699778824273932) (lf 7449976939) (lf 7449976939)) (node (lf 3359063) (lf 9003056050843736145988) (lf 3359063) (lf 3359063))) (node (node (lf 15100813465) (lf 117653516009500) (lf 15100813465) (lf 15100813465)) (node (lf 102158438020456222141603906) (lf 1004413778718703654) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 9002758786880050085908) (lf 16577896691) (lf 16577896691)) (lf 1008895936393117712)))) (node (node (node (node (lf 1597573) (lf 1080971123154092056) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 1008926169741606940) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995624981) (lf 111063492804656) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114405) (lf 882786896194338836) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403029131) (lf 116561319460928) (lf 10403029131) (lf 10403029131)) (node (lf 7583834161) (lf 116556554731584) (lf 7583834161) (lf 7583834161)) (node (lf 8191345281055680184474) (lf 1062960569982378058) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 8707908128071660404772) (lf 2105535) (lf 2105535))) (node (node (lf 14161207443) (lf 783705504295010320) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475160) (lf 115461539487826) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990819) (lf 7453232278088559411208) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 1098993765584617520) (lf 3162419) (lf 3162419))) (node (node (lf 51129505521685) (lf 7600878297068635340824) (lf 51129505521685) (lf 51129505521685)) (node (lf 7315628107) (lf 81370236452884) (lf 7315628107) (lf 7315628107)) (node (lf 1957999) (lf 1062926485121531916) (lf 1957999) (lf 1957999)) (node (lf 3260771) (lf 8707854110164899299410) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2483134469) (lf 117660831105052) (lf 2483134469) (lf 2483134469)) (node (lf 7046897703) (lf 8855364992568851546158) (lf 7046897703) (lf 7046897703)) (node (lf 16443482325) (lf 97862910869554) (lf 16443482325) (lf 16443482325)) (node (lf 16577781943) (lf 9003001981259928535060) (lf 16577781943) (lf 16577781943))) (node (node (lf 79174300680324) (lf 113260637421646) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466533) (lf 8855392031758801862734) (lf 1466533) (lf 1466533)) (node (lf 8389402717) (lf 1044950569250971730) (lf 8389402717) (lf 8389402717)) (node (lf 8658034785) (lf 8707691956389057855526) (lf 8658034785) (lf 8658034785))) (node (node (lf 14295441557) (lf 79173159174160) (lf 14295441557) (lf 14295441557)) (node (lf 614467) (lf 1004413776705437704) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 9002839845076273135624) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 8117477220718175928376) (lf 3506497) (lf 3506497))) (node (node (lf 778263) (lf 8265069170114444247064) (lf 778263) (lf 778263)) (node (lf 44535523139655) (lf 1004411579561197604) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 8117477196528920117260) (lf 16040911023) (lf 16040911023)) (lf 3424633))) (node (node (node (lf 1105927) (lf 963865988708352046) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 100063880151094) (lf 11745452171) (lf 11745452171)) (node (lf 14430036119) (lf 909834883244310596) (lf 14430036119) (lf 14430036119)) (node (lf 16712114361) (lf 990882084149395492) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745222791) (lf 1008926176385433690) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 8265123246295321624660) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 1099005860212703327) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 828760191729549360) (lf 3326217) (lf 3326217))) (node (node (lf 14429642887) (lf 8855391997673941401616) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504384708614) (lf 860278797688422412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 9002956938666584981512) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 9002920942854914785348) (lf 3457359) (lf 3457359))) (node (node (lf 1318945) (lf 1008889887736987672) (lf 1318945) (lf 1318945)) (node (lf 62128917192783) (lf 1099000915631702052) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837160) (lf 738671705970737172) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 95668450910254))) (node (node (node (lf 1677860873) (lf 100066497888310) (lf 1677860873) (lf 1677860873)) (node (lf 61026184060943) (lf 131948912050234) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843353) (lf 108858027147334) (lf 1843353) (lf 1843353)) (node (lf 114852675792889672658419804) (lf 8560172045895129923620) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 720655664502898824) (lf 7822104113566684741648) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 1117010363654537302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 7748299118475156291592) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 990899676335603760) (lf 3522845) (lf 3522845))) (node (node (lf 101715094446217) (lf 1116971880747565072) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663051) (lf 1044940126306500620) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 7453223273088327909388) (lf 16846266603) (lf 16846266603)) (node (lf 3359067) (lf 1044946171204337738) (lf 3359067) (lf 3359067))) (node (node (lf 303139) (lf 123151745286172) (lf 303139) (lf 303139)) (node (lf 120410953392339) (lf 1004418176765280294) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 945837291111579668) (lf 16577880275) (lf 16577880275)) (lf 89619862355984)))) (node (node (node (node (lf 1597575) (lf 95668450738204) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 123153624596508) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327672045637) (lf 12818448432) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 8707745989688981749780) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624270987) (lf 123156241842240) (lf 13624270987) (lf 13624270987)) (node (lf 32439284424723) (lf 117656066375744) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810525) (lf 122609640030288) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 828753594659766310) (lf 2023663) (lf 2023663))) (node (node (lf 7748434236364146507923) (lf 8264925050528321617936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 666607518017028104) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 828737101985349640) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 1062977062656868400) (lf 3424567) (lf 3424567))) (node (node (lf 10478164982626875818004) (lf 9150404799263056248856) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7315529797) (lf 1062930883168428052) (lf 7315529797) (lf 7315529797)) (node (lf 7584210991) (lf 828739302619283468) (lf 7584210991) (lf 7584210991)) (node (lf 3211631) (lf 9003056064037875679324) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630814725) (lf 131954482479132) (lf 4630814725) (lf 4630814725)) (node (lf 7046832165) (lf 8855392014166615818286) (lf 7046832165) (lf 7046832165)) (node (lf 134705007206597) (lf 882806688410271800) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 6789149506826970382372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 1008922875703066708) (lf 5301739535) (lf 5301739535)) (node (lf 16443138213) (lf 9150548944137946316878) (lf 16443138213) (lf 16443138213)) (node (lf 6241820701) (lf 1099000918718709842) (lf 6241820701) (lf 6241820701)) (node (lf 8657838145) (lf 8707745999584586399782) (lf 8657838145) (lf 8657838145))) (node (node (lf 1677910035) (lf 1008885487811166224) (lf 1677910035) (lf 1677910035)) (node (lf 1663171) (lf 1004418174752014344) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 8117450172732132589576) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 1062950674377605176) (lf 3195205) (lf 3195205))) (node (node (lf 1319055) (lf 8265096191712208519192) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 90166329475108) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913457) (lf 990868890010124300) (lf 62129856913457) (lf 62129856913457)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 1080959579020197934) (lf 2617368583) (lf 2617368583)) (node (lf 1400997) (lf 9150539923744552026166) (lf 1400997) (lf 1400997)) (node (lf 1761493) (lf 945863680263340100) (lf 1761493) (lf 1761493)) (node (lf 16712016057) (lf 801730898994544676) (lf 16712016057) (lf 16712016057))) (node (node (lf 26939175837705) (lf 1080987068958376032) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 9150666041026793046100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 630578717843881992) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 1044932977064558640) (lf 3277077) (lf 3277077))) (node (node (lf 18143619751945) (lf 8855401004873196158992) (lf 18143619751945) (lf 18143619751945)) (node (lf 127008023109831) (lf 882810539720867852) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 9003056017858387312648) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244369) (lf 1062957271447371844) (lf 3244369) (lf 3244369))) (node (node (lf 6509830173) (lf 1008901980485435420) (lf 6509830173) (lf 6509830173)) (node (lf 6510223377) (lf 1004400584578973734) (lf 6510223377) (lf 6510223377)) (node (lf 140753663541480) (lf 7748371182666264117268) (lf 140753663541480) (lf 140753663541480)) (lf 107212047613968))) (node (node (node (lf 10268778631) (lf 113262784528442) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943849737030778894) (lf 1080980466318344250) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794139) (lf 1062972120894373958) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 8117477209723059650596) (lf 1056887) (lf 1056887))) (node (node (lf 87970662154376) (lf 8855121781696298680336) (lf 87970662154376) (lf 87970662154376)) (node (lf 35737953558553) (lf 1080987064193646688) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 6125057697579801018376) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 108857020432432) (lf 3473695) (lf 3473695))) (node (node (lf 10805780617) (lf 981868287690506264) (lf 10805780617) (lf 10805780617)) (node (lf 1053962173398212802) (lf 1062926485121916940) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943787) (lf 8707601870102859120652) (lf 16040943787) (lf 16040943787)) (node (lf 3490139) (lf 8560280153176907939914) (lf 3490139) (lf 3490139))) (node (node (lf 1351843) (lf 963883575726948380) (lf 1351843) (lf 1351843)) (node (lf 133605361377491) (lf 1044926379995160614) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 1098959680723877908) (lf 16309182643) (lf 16309182643)) (lf 783715955561054232))))) (node (node (node (node (node (lf 155655) (lf 107212584730648) (lf 155655) (lf 155655)) (node (lf 1315106069256880132) (lf 1008922871206674460) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8043744303020015894674) (lf 1099000915765919782) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867093) (lf 828743700665794580) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 684626317392527492) (lf 131954482479162) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1071961176664227982) (lf 1080977167783411776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439131) (lf 990902981514461258) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 1044925280483409956) (lf 974943) (lf 974943))) (node (node (lf 5570207763) (lf 954842291477118992) (lf 5570207763) (lf 5570207763)) (node (lf 4362543129) (lf 105014367084580) (lf 4362543129) (lf 4362543129)) (node (lf 1990887) (lf 8117306057544056471560) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 115454224498736) (lf 3309861) (lf 3309861))) (node (node (lf 3959660571) (lf 7600842268271616311320) (lf 3959660571) (lf 3959660571)) (node (lf 5436432453) (lf 860278798225293332) (lf 5436432453) (lf 5436432453)) (node (lf 68727060930667) (lf 8707610877302113878028) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440993) (lf 1098993765584617552) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 13086703644) (lf 1597587) (lf 1597587)) (node (lf 3825524773) (lf 963865983540789294) (lf 3825524773) (lf 3825524773)) (node (lf 14295916741) (lf 127556167467056) (lf 14295916741) (lf 14295916741)) (node (lf 16712130803) (lf 945837291111841812) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 10939760704) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 123153624596544) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294557) (lf 127558314950736) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445859000902036996286) (lf 990883183661023270) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182981046451145187346) (lf 8264961079325340647440) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1564847) (lf 105012487651336) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 1062924286098276360) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 882806687403638840) (lf 3506491) (lf 3506491))) (node (node (lf 270359) (lf 954846689523925016) (lf 270359) (lf 270359)) (node (lf 7315628101) (lf 1004393987374891044) (lf 7315628101) (lf 7315628101)) (node (lf 16175194347) (lf 882782498147827724) (lf 16175194347) (lf 16175194347)) (lf 3506545))) (node (node (node (lf 10000375941) (lf 878301994572759086) (lf 10000375941) (lf 10000375941)) (node (lf 7046897713) (lf 9150666020136072118318) (lf 7046897713) (lf 7046897713)) (node (lf 65426780905495) (lf 122607895183416) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259417144) (lf 8560036937906308562980) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301985295) (lf 1008923975214694486) (lf 5301985295) (lf 5301985295)) (node (lf 16443187365) (lf 1008919574550937678) (lf 16443187365) (lf 16443187365)) (node (lf 123160135155924) (lf 1062970465587028060) (lf 123160135155924) (lf 123160135155924)) (node (lf 3162371) (lf 990883183661285414) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 7896134284241535614992) (lf 5838921751) (lf 5838921751)) (node (lf 14295801989) (lf 1098953083654496264) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 8560199052099731406856) (lf 7047274535) (lf 7047274535)) (node (lf 3211591) (lf 8707908139066776682552) (lf 3211591) (lf 3211591))) (node (node (lf 1564827) (lf 8855401009271242670104) (lf 1564827) (lf 1564827)) (node (lf 999912930287337614) (lf 990882084351082532) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991999184944) (lf 9002956940865608237068) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3441021))) (node (node (node (lf 13355835527) (lf 107214061666350) (lf 13355835527) (lf 13355835527)) (node (lf 1351821) (lf 8265123229802647207990) (lf 1351821) (lf 1351821)) (node (lf 1761433) (lf 1044942872669577284) (lf 1761433) (lf 1761433)) (node (lf 8255135803) (lf 8560118002699601379364) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907429028706310520840) (lf 1117024662070427760) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 135802102669479) (lf 9150566962934502342742) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 8117197971152999383048) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3424537) (lf 1044936275599491120) (lf 3424537) (lf 3424537))) (node (node (lf 10330428900450345598984) (lf 9150566924451595370512) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630345) (lf 1004413776973873164) (lf 1630345) (lf 1630345)) (node (lf 16712081641) (lf 7748299120674179547148) (lf 16712081641) (lf 16712081641)) (node (lf 3277139) (lf 8707854102468317904964) (lf 3277139) (lf 3277139))) (node (node (lf 6509830161) (lf 1008906378532012060) (lf 6509830161) (lf 6509830161)) (node (lf 50033618231379) (lf 1004410480183771174) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 7231871355800711905300) (lf 7852679219) (lf 7852679219)) (lf 107212047908880)))) (node (node (node (node (lf 1138821) (lf 963877532842246168) (lf 1138821) (lf 1138821)) (node (lf 3691372583) (lf 1080981565829988380) (lf 3691372583) (lf 3691372583)) (node (lf 1744981) (lf 107758515421232) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 8707691946493453205524) (lf 16712114419) (lf 16712114419))) (node (node (lf 2885804043) (lf 113262784528448) (lf 2885804043) (lf 2885804043)) (node (lf 35737416622097) (lf 1008922871206674496) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003407855819) (lf 1044946171204460618) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 8560280132286187012132) (lf 2105591) (lf 2105591))) (node (node (lf 12013707411) (lf 1116971880478375952) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 105015709261880) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 747672308155727880) (lf 1925315) (lf 1925315)) (node (lf 3326251) (lf 134148203872304) (lf 3326251) (lf 3326251))) (node (node (lf 14698111115) (lf 9150368770466037219352) (lf 14698111115) (lf 14698111115)) (node (lf 6241738821) (lf 1004410478975811604) (lf 6241738821) (lf 6241738821)) (node (lf 16175177963) (lf 76971183046668) (lf 16175177963) (lf 16175177963)) (node (lf 3539297) (lf 1062977062656868432) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483101701) (lf 13086752796) (lf 2483101701) (lf 2483101701)) (node (lf 3288653833) (lf 95665833639982) (lf 3288653833) (lf 3288653833)) (node (lf 121510330785941) (lf 134153237332016) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 8560235087493820203028) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946263557) (lf 1008919579315667022) (lf 1946263557) (lf 1946263557)) (node (lf 12416606373) (lf 7896161339924160348238) (lf 12416606373) (lf 12416606373)) (node (lf 6510321749) (lf 134155384815696) (lf 6510321749) (lf 6510321749)) (node (lf 8658067553) (lf 7231952430489609371686) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268876947) (lf 954842291477364752) (lf 10268876947) (lf 10268876947)) (node (lf 96718788228421268019740704) (lf 891787499385962504) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906709733) (lf 8117396129536604045320) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 8707746009480191049784) (lf 3408193) (lf 3408193))) (node (node (lf 221199) (lf 83571205734424) (lf 221199) (lf 221199)) (node (lf 12249124504285802479684) (lf 882810541331480612) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040943823) (lf 9002893890470824935436) (lf 16040943823) (lf 16040943823)) (lf 3309941))) (node (node (node (lf 13221666949) (lf 107214061174830) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786848202760) (lf 1008906378532094006) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 16577650899) (lf 1062950674377728056) (lf 16577650899) (lf 16577650899)) (node (lf 16712130745) (lf 882795691481890852) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892722831) (lf 117658683932758) (lf 13892722831) (lf 13892722831)) (node (lf 2007189) (lf 8855401042256591503444) (lf 2007189) (lf 2007189)) (node (lf 1826911) (lf 1062977068226936936) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 8707908129171172032550) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 9150512881256066826256) (lf 12282159251) (lf 12282159251)) (node (lf 12027736550504854511682) (lf 860277698176778252) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 1044909887320621064) (lf 15638257831) (lf 15638257831)) (node (lf 3342663) (lf 8117477227315245695044) (lf 3342663) (lf 3342663))) (node (node (lf 1564815) (lf 981868289972715544) (lf 1564815) (lf 1564815)) (node (lf 6510223439) (lf 1062954526426628132) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279994892218925104) (lf 8707908114877520871436) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 1008913531129298998) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129753781928076) (lf 113254932676666) (lf 129753781928076) (lf 129753781928076)) (node (lf 2040021) (lf 1062972120760156228) (lf 2040021) (lf 2040021)) (node (lf 68727732084845) (lf 882795692287361060) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 79724190736521) (lf 684626312090026000) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1008923972597448790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304993) (lf 6789068426640514777096) (lf 15101304993) (lf 15101304993)) (node (lf 3391773) (lf 909834881834975280) (lf 3391773) (lf 3391773))) (node (node (lf 10268893321) (lf 1008885489690476560) (lf 10268893321) (lf 10268893321)) (node (lf 15637979273) (lf 990896930777956364) (lf 15637979273) (lf 15637979273)) (node (lf 7315742763) (lf 738667307924226060) (lf 7315742763) (lf 7315742763)) (node (lf 3408215) (lf 9003074065242245660740) (lf 3408215) (lf 3408215))) (node (node (lf 15100813457) (lf 113254932676636) (lf 15100813457) (lf 15100813457)) (node (lf 102157552558725185994768402) (lf 105014501179430) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 828743699055116308) (lf 16846332147) (lf 16846332147)) (lf 1008913528579162128)))) (node (node (node (node (lf 1138823) (lf 1116999920173121560) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 119855089664028) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158341) (lf 111057050353712) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114389) (lf 7748515297854340235284) (lf 16712114389) (lf 16712114389))) (node (node (lf 11476770955) (lf 117660831105088) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 981902372551442496) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956933029675162) (lf 1062972121162809418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 9003056033251550101540) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 7600842263873569800208) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 120959097626716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1597603) (lf 747672310303211528) (lf 1597603) (lf 1597603)) (node (lf 3309875) (lf 1044956066809086000) (lf 3309875) (lf 3309875))) (node (node (lf 51129237020685) (lf 7822239225953552613400) (lf 51129237020685) (lf 51129237020685)) (node (lf 6241738765) (lf 945837291984273428) (lf 6241738765) (lf 6241738765)) (node (lf 7584211051) (lf 1098955282677366796) (lf 7584211051) (lf 7584211051)) (node (lf 3309923) (lf 9003002015344788996178) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630618117) (lf 119859854393372) (lf 4630618117) (lf 4630618117)) (node (lf 7046750217) (lf 9150512897748741242926) (lf 7046750217) (lf 7046750217)) (node (lf 14832803989) (lf 1062947375842844722) (lf 14832803989) (lf 14832803989)) (node (lf 16577650871) (lf 9003056024455457079316) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 113262784905294) (lf 1171471) (lf 1171471)) (node (lf 1466517) (lf 954876379022393422) (lf 1466517) (lf 1466517)) (node (lf 6510321693) (lf 1062964968028889170) (lf 6510321693) (lf 6510321693)) (node (lf 8658034753) (lf 882796791798988838) (lf 8658034753) (lf 8658034753))) (node (node (lf 14295408773) (lf 927820693310537744) (lf 14295408773) (lf 14295408773)) (node (lf 680003) (lf 74773166686216) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 7453367386077380771848) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 8707773031077955321912) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614215221262) (lf 8855364980474223640600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 61028331806791) (lf 909817291058266148) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 8707773006888699510796) (lf 16040714415) (lf 16040714415)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 963877534318641198) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 7822347328837284118582) (lf 15772016811) (lf 15772016811)) (node (lf 135804116164807) (lf 1004413780731969604) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018089) (lf 1044925280483147812) (lf 17249018089) (lf 17249018089))) (node (node (lf 13892706439) (lf 1117012567442522202) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796951) (lf 8855446078252865290324) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 1099008059235991647) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 882803388063301680) (lf 3457297) (lf 3457297))) (node (node (lf 14429905047) (lf 9150539902853831098384) (lf 14429905047) (lf 14429905047)) (node (lf 14430101703) (lf 1004393985764278284) (lf 14430101703) (lf 14430101703)) (node (lf 15503777959) (lf 8560280116893024223240) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 945863679390908484) (lf 3490127) (lf 3490127))) (node (node (lf 2214830105) (lf 9150666008041444212760) (lf 2214830105) (lf 2214830105)) (node (lf 53331750412305) (lf 105014500917286) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731837160) (lf 6789140490831622602772) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 10939293754))) (node (node (node (lf 9739988966106397196292) (lf 107214598537270) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026049810447) (lf 136347495432250) (lf 61026049810447) (lf 61026049810447)) (node (lf 16711950489) (lf 990900776048754758) (lf 16711950489) (lf 16711950489)) (node (lf 14020102025499227619420) (lf 8707745998485074772004) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 79724123619464) (lf 7895891089861657165840) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 9150593986731289870426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 8559955857719852957704) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 1044942872669356080) (lf 3359007) (lf 3359007))) (node (node (lf 10268876937) (lf 83567178907672) (lf 10268876937) (lf 10268876937)) (node (lf 6107553867) (lf 1044912086343999500) (lf 6107553867) (lf 6107553867)) (node (lf 15906726091) (lf 738667310071709708) (lf 15906726091) (lf 15906726091)) (node (lf 3391835) (lf 1062960569982255178) (lf 3391835) (lf 3391835))) (node (node (lf 319523) (lf 131948912050204) (lf 319523) (lf 319523)) (node (lf 133605361361107) (lf 990896932522786854) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 990873288056373268) (lf 16577880243) (lf 16577880243)) (lf 107212048400400)))) (node (node (node (node (lf 1204363) (lf 107214061027356) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 95661807058990) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995510293) (lf 115455096930352) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 9002893894868871446548) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 123158389325888) (lf 11476885643) (lf 11476885643)) (node (lf 63225878470707) (lf 1008926169741606976) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510321755) (lf 120952655151184) (lf 6510321755) (lf 6510321755)) (node (lf 2023647) (lf 882796790993518630) (lf 2023647) (lf 2023647))) (node (node (lf 1220629) (lf 8855220860888101011472) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 860277697908342792) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 882780298319101960) (lf 7047258181) (lf 7047258181)) (node (lf 3506487) (lf 1099005860212703280) (lf 3506487) (lf 3506487))) (node (node (lf 10478164982626875817996) (lf 83567179153432) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5436383245) (lf 1062972117538930708) (lf 5436383245) (lf 5436383245)) (node (lf 7449960495) (lf 8117396131735627300876) (lf 7449960495) (lf 7449960495)) (node (lf 3285391) (lf 9003074078436385194076) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 136352529055772) (lf 9463472261) (lf 9463472261)) (node (lf 3825508361) (lf 9150539919346505515054) (lf 3825508361) (lf 3825508361)) (node (lf 121510330671253) (lf 1004410481391730744) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515496) (lf 7231871364596804927524) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3154239499) (lf 1008922877850550356) (lf 3154239499) (lf 3154239499)) (node (lf 16443138197) (lf 963883578277150798) (lf 16443138197) (lf 16443138197)) (node (lf 68725718556701) (lf 1044956072647655516) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018097) (lf 9002893904764476096550) (lf 17249018097) (lf 17249018097))) (node (node (lf 1677910023) (lf 1080943082922835984) (lf 1677910023) (lf 1677910023)) (node (lf 1728707) (lf 990896930509520904) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845)) (node (lf 3260741) (lf 9002956965054864048184) (lf 3260741) (lf 3260741))) (node (node (lf 1564833) (lf 8855392002071987912728) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 122606553006116) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 1044912086343876620) (lf 62129722695761) (lf 62129722695761)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 1080971124630487086) (lf 10134560903) (lf 10134560903)) (node (lf 11476967565) (lf 8043744286519220420662) (lf 11476967565) (lf 11476967565)) (node (lf 14430150809) (lf 1004418178778546244) (lf 14430150809) (lf 14430150809)) (node (lf 9445854497302812360888) (lf 8560090981101837107236) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 44531361882121) (lf 1117015863829921888) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 1080980467123880020) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 6789032397843495747592) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 882806686598234160) (lf 3293461) (lf 3293461))) (node (node (lf 31337759285257) (lf 9150548910053085855760) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466157489704943750) (lf 882782499154460684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 9003074032256896827400) (lf 16175145191) (lf 16175145191)) (node (lf 3293521) (lf 1098986069003206724) (lf 3293521) (lf 3293521))) (node (node (lf 2214797329) (lf 1080959575597105180) (lf 2214797329) (lf 2214797329)) (node (lf 7583965201) (lf 860288695038050342) (lf 7583965201) (lf 7583965201)) (node (lf 140753663525096) (lf 8560027921910960783380) (lf 140753663525096) (lf 140753663525096)) (lf 783715955024183312))) (node (node (node (lf 84122371432581) (lf 116561319460922) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971431) (lf 1008923970718318650) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 1098987168514957382) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 8560199067492894195748) (lf 1056879) (lf 1056879))) (node (node (lf 1204243) (lf 9150269686876188377104) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 1117015861212676192) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 738665108900970504) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 111056043720752) (lf 3490079) (lf 3490079))) (node (node (lf 12416458905) (lf 1008889885857382424) (lf 12416458905) (lf 12416458905)) (node (lf 981897982089117834) (lf 1062972117002059788) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250187) (lf 747674507178983436) (lf 16846250187) (lf 16846250187)) (node (lf 3539291) (lf 8707854105766852788298) (lf 3539291) (lf 3539291))) (node (node (lf 1368227) (lf 1008919572671741980) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 1044957720237375526) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 7748434233061047418900) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878297595049787416))))))
set_option maxRecDepth 524288 in
private def p24741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1efc2d2475b8f7e1d6a3c8c7bd0f211b1e3de86c68ec71ef43b1468b8fa21a2a3cbc7d30d151e563e6868a8b4b1e742d244f98f2a13e23c9c79309f11e463c884f88e031e6427c46ff8f2e13e20dbc6ff036d1bf637e81b68df71c040db46f78df606da369c6f7036d002e369800a8da31b4400546cd8d9a002a363c6c70015421e027843f06910c5e18f831686330c7c18c448189a61202224c4d50891112e26a844a8777135c1dd43f1866e0fc2842c4d109cd138e26884e289cb13442725071867241c26f4c1e91bd140e60ff90389f4b0ce47d250438672410a826c2012099410619f90408e2b14cc38a500183ce40027f1c6bd1fc5402619e9008a01f17f48074ff3867a3fca7fec33d1ff93f660258fd89fe3136c7f84fc7864e3f1a141c32705050f3626f83cca0df0cf47d2449389b6124a1a4c33906910e1619e838486ff0cf41bf437d867a0df21e3c4df078d0f1626f83c48797137c1e542f1864a0bc217ac32505e90bde19282f6880b0cfc202422183fe088210ec1ff0439088e0ff8222881b0cfc2064407867e101a10dc1ff0435116626e845885df0c9417742f3864a0bca155c2030555096e100825a86bf0cec1af4381867a0e021c1c33d0705102e19f840a8937136c24d449789b6125a24ac4db0929126626d849889e31364278504b867641ba81bc33f206d145e28b904a9fb70c947ed45df83fe177a841c5ad0bb9420607d8065043d41fe0b1907d8f0e1b9e3db86e6850b086c1108553050941ee14080d5019a021a37cc6f9036d41e601d83428e171edc38550778e3e1dce3c687728e3b1edc38e507583d603ea3d7c60906861d043d74de7820a294a639cde718e541ce36f87aea0e314e41a4506f80da155c1af506d81aa0344014434386620d0a75cc509003a087a6f4c4d10d7a139a204c33f0811379e6f38de908463ae26f3c41b082e379a835c327019a3f1a834c1db030e06727b0c41b1ec1419e0c780c903a51bd639c86f4a09f07a482750658316199c1f38480a0c707ac0c144eb89a213aa830c5a90b4e146282fc325029a0bba82ec7870f6b1edc3da505b89a2077425984e693270c34181830913254166186830910113b362a785689b730e441d58db89d7f03f439d4ded9c6a3da420c8f9694a70cc401d812920420d0a204c5fd08112676529899c98e737b476684191d7d2e8e5d18cbd083231ca82bcefb1bfa106478a44098236102282ac9c100ea255a829c4bd095e286a828c8a5060e205a827c4d10d7a139c7f3832ca09b0cf42c08518a097142400e8220a093010c0308086a08f15bc04584f904a61e64387c72b0e1d294e183830114a541160e081cd0305410e0288348933b267417d89aca0830444205503f802a0074043503d808204e481dc019010d40e60308220a06f136c26e8404a06b15542a986a6854307ec1505033867e04442044dc3867e10226d8cdb11b720ed46e14f4b9e963d541da8f5ea06307fc2a7821ca05f02ec13d4287864e0a1a2dac2830b6316d42d88518a05b40b48178da90722372a817d02d205e0e3c6d6502f872a40b66db8db5074e3692815c3a3073e0e347a75029a052347406f8d88a05303840718cdea04f0e5c1c98f668e831e043a05025820e00e420d8fd51fa204a236fc7810dbd408e1868608a0431d0c370c72b0dc1407e1d383a919d1407628285070cd93eb62ab8faca0371ac4195500189a21ae41f084e88e2b14d42978e768cb307bc800464d8c9a196435340fd8f7a1c5207bc0fd037a03da80cc28d052a245280bd0170a56149c7b750179cee148c73c5015847608bc71f50139c9e08a474f5011a0223d742948f92a023148c2928f5ea01f046c20642db86420b6a7f1c31d1fc5403619d806701b20d7a769c1f903f63b4a805c0291f620aa4179500981320dfa803c72d0e231f3c38850059baa08a46f250038f0a1bbe3e286eea003033407d4fff9ca63a8c1148d20843f07fc10f4ffd81320e027d6c1ff1f593fde78683911dfd37066e08f5d1fee3d326e0cffd07260e446e04ffd9eee0eac6d94ffb84523a226a2cd391aa20e446a24ff98312120a7fbc3990722369a7fac59d051a17321e4c4df01b20f227f9c09907053fc633483f7092d3fbe69c8d51075633927f6cfed1eba0ea46e04fed874e0eb46d34feb9b7a3e2c1d58f589fd3033407b4fe78e6a1e2e3c6878a9fcb0c8417d8fe383d20cba7f0c0471f7a00a27efc423020a04aa7eec5ad0bb519ce33984210c151b3e36787ad0c153f6e31b815705e53f6628984ff06913f5e2e985d10d4d3f5629582069fa707740db84e70dee1f3c3c14fd18e0a1b763cf86dc9f9f050c30f8fcd82ce191c7e5c6eb0f1a1ee27e4c5ab0bb53f1e2d682869f8b0c840a0862105ba3f0e323871b0f9e1eca7e0c64b0cae1a9a7dfc33d1f7d177e2a782e500d208822ecc5d90d22177a7dfc58101460e027dec10d0216074a7ddc7150f7a1eaa1e4c5b707913ee619382849f6f137c1e4474d859637ca3a2c7810e991b2636487448ecf0e5477a47478d9e1d9a365c6cb0e8d0a0619382809f6b1e2436bc7a50dad3ece0a8815500513ec60a9814f005105260a5814900513ebe2ed852f0bb93eb603682209f571c843e787c0865b0c741964fa9874e35327d3cfa71e6e0eac7924fa787320e4c7974fa580960d227d1c1e90655) (q (ReplayFast.packedGroup 6 0x462e1228b22a3130db45f15077a0ee457a8c3c54506ab016c1aa5033889a40ca8c2c53d087245f28c1c2070c121e6438251818a5a45fe1b58be2a2fb01141a4517b84762f5a8bcc325064e45de030821aa2eb0c7c3328794a2e708040ff8282a2e3100422c45f78bf617da8b7c6650cf1446e014906d223545b605681d9033d45ae361909c8773031c1dc50c186f243028b4c68f0d3a175a8b3c61f0286112a8b2c55906e544be357912ea2c70324065802880ff01fc03c8028862f061c3328316a2c318d417b449f893e0ddc1e78f72a2bf18940a382dca2bb12e40cf515b8286187c22451598982433274ac7090e01356e78e8d5b04763a528abc23f1cad45562968342a1ff061c87f5153a2a64554733823b1dcd455612482431c99454e68e8d31047a3402879cfb100520a941794fe1812e08047f050aba15642127e9c18703ba43cc3328fd2a2a30c140a0862105b942662ad9098a29f055c22c49838942260a8a6c1e302cd452e0f186e49eff187c3214f4fa05a1f0c7a783ab1efd046608c811503a5452625a84b7093e285a8a3c4b5096e260a505c4b5096e12bc50551458d6a439e0f190e6a287450c4b683cf129d450e1ee83d31589442e06b85ab221545061e88ac495932b2457d513f8b6e03641e542db828e0b6a89ec7230e5d2b261e78ac8a24344844b683db12e144861ee83df15f543fe890819ea04f076435680ad204d12ce0ec83e10d7212cc87f513b81aa085414346fd8dfa03a289cc1e71f6a03aa895c5b7225544de0e582f6a26b12d42608a1aa26702b48665131828606da897d085211219da51bc0bd017628da845c6af211544b619f833d092944ae06c828685b7189416d5129831a074a893c68d0d221264892c1c51f6d448e865819ea2431bcc39350cd830e1994866819ea23f092c2e6511da19619da88dc2551f7144660e28498a12b036484a426584ca3f7237cc1430df1445e1b885dca22b012c8385113a1124212888c1c501f541f60ee812320fa416a853c1e9214d443e06480f89fef3fdc778510d8ee21e1a885c35b079544261969107833e44163798734a20702f407450e5a1ca0d0a813c58d204d44060a081668dfb1b5c37e507da0fa05a287fcff5200143f66c88d8b071e363287dc3770773168c1dc45f78bee1a9a87cd0f907520e5c77750f99dea0e4c78050278176167481350f78d620cb287ac1d921ae43ce25c86af09d13fd63c4879f0dae1e0c3888297017616747fa87bd046e03aa878c1870cca0c62877c6b121db0cb4875c67921d31e7439750e789d641f40b350e58e121d0a7dacfb509d5438e0e581828907199c1bb8482a1c30cac3758166a1bf176486ec26d01ed436e2c88518a1b302cc0588028a1af061c25c81dd0f0a1bbc056819ea1ab053417950d3808e02d2868c0cb01f5433e2c686ad0982062433183770cf21cac24146f98dde1be2866c67921971bd43e550c9819e03ea863c22901c94316128826ea187021483a50c186b2146285fc061043d0da61b480faa117422c27450bd8a9e087a372c14302cd058637281609eaf106c7ab50bb831212b43318482a1730d9c07d472b8e561f2285bc357078d19fe091819c8b9f0c641288fb88b93173c33f85c8a16b076c85850ada15a42ce39a878b09d542c635d832ca15f03347dc50ad8d7a0cb2855d003033d42a60669096a14f1af41968fe709d142963cf85cca147061c0cf50a1873a362a84fc19f200613a23d4c7370f5142760f784f08dcb1bbc37246eb8dd61cd284dc16b03a542662cd85cc8f4f1e2c3d350978b5a3ee284ac5b71f71424e2d1827a99db347c694842319d91bc636b86f0a1231d1c39f508f8cc61202846c3931cdd422e33c90898f3a1e12833cfb501d5419611b8e56a0b31cd43c58de8a0a31e543c150478a5e15a2817c1b70f2d409e07485cb0db71b6c3d450258b560f2a80dc017010d406629487ae89f31e6427c50158a5e3b32809c5ab0ba91e8e33187a2a01716ac2ee4ff99c9e14a472d4fed8d5e3fae25c90849fcb105c6f84fdf8e4e1abc25c878b21093f562d682829fa70c64394878e9f8b19dc29186789f4707e4823499d864a402a4c9c4d11fa50a160ff82848b6b0c9c2da47d3a02a404a273c6b509cd19ce29186728fa30c147e247cf9fda3faa3e6c4db20cd1f1626990648f870e6481347bfa0b241423dec323205d1ede4c9899c8f630a5c80c47ad863a406a3d2c1f520491e8e2698ff88f1b00e47ea47818d7a3f923bec03b1fbd0cbe18e832e84a707e412944e989a213a21a7c333069d0d56199835485bb0c8416e427b864609ea13ec32304f9081e0fa8206854707ec1514739863a3e8a195c31d06550ca618e832886a30ccc1a8435386660d4a1f6c33707d90fce19b83f287df0cdc1f7448389a6120a1dcc4d707711bee39c86fa8e6f1ce439b47298e721ca236dc7390db506de3c681b68de71e3437947578f1a1d5a395c78d0ef91b663c686d88dd71e34375400b8e56002a384c72b0e111b5639586d48e331cac38c46d18f021b423afc7810ebd1da63c087688f3f1e943d147558f4a1d523b8c7b70ee11e763e287c28eef1f143bb47518f8a1d42391c7c50e451e563e787948da71f3c36947758f9e1dd23b6c7cf0ed91d4e3e787528e431f3c390471b8f9e1c6a3ccc79f0f591d763d8875c8b4b) (ReplayFast.packedGroup 6 0x1ed432349cf853242924bec97d2326273425c89cea327128c25689d4a3231a8434985dca31f136c26f900922fe2de41d58cd2a14b1aec2cd81e507b24294197518d8d720f84800918b8f4e1732852d0a50e6546162f89036a3030cfc807517f89b6137c87ec57706f943e626c84db098943b6358866321d9333e87c90fc8bd317a433282a2930712d4321905d210925f64be898312fd1da62a78cce8e2f1da438b517b8e0a0fb28a7c57707011e360fa878ca213056c23d50e58492396a6f3c17f02e2074a667c2df0441331631b914e985f0cac5e7864297bf07dc6178bde997f0a8407e8702985f30bc0fb4b7b87222dea617cc65197e108c0198225044e30bc1628c0a997f00cc1128b88991b076c8844c87833e44143d64c658a5a030a3cbc1090f2d3016296803d040d1e5e2f583f086b70d6c3cb4bcf8e6e1eea5ddc2a30e321c025a7c737065d07de5a78bae80bb07dc047805d00152d3e5a78bbb04da0e745e747d185421f4438b4c018e7e0d0a5fdc4cb08d613225fbc22d17512fce0af8a5297df17cc30c4beb8022007c05a4be38cba0c525efc033044a30325edc63d0c11088e0838128806700cc19283272062088a5ebc53123312f16192832720612e961608c3a8e8b1d1437f4b7596ea09a46674b7598ca0eac1338b74970f1a8c34a85dc96df003400c8138818700f406142ab8e12081a111c0330556088a5aac4fb0a0e186259fc5370c3214342c94b0b89f62c2a599c1431efe2c8e7e58162961714142c94223844645e41b94a5d85f6297253cc5771ff9295629b8618929b108c6f347d18e820d0a34dc5810146096a155c033064a0c9c15584fb04390c6e0088348855700cc155869b06351c163a3874a8d3711c4192846f0f6e0c54622435b89ae031c0db431b864a0c9c18d42ab864a0c9c155831b8692003410d42ab85560d6c18d869b038e109c219849686b70aac34a81bf086613c41ad838906d60db45998c8d0d46073c34a81bf0bba03ec60a80e30b8610c64b583cf1299088e19283270aae01b4111435b990e0e2c1c68cc516de09ac5e2836b197e45e41218b3e86370c94193837d06fe141400b822285571a8c0e78325064e0f2c1ac835b044500ce34d81c700662e1c1558bf706362f8c0278bef07420e8c1c48c0116aa2fac29c80990aee0d241c18431092d148600b80b485570aac5f1831b97de0e7c1ce8b5504da3002155cbef00662e1c35181cf009e421c21f907109fa30041d2838b16aa2fac7fe83610795030e8728206817f15141a7403397de02fc0618c0508462f8c0198539180213f42108bf708362fcc1d2838b16aa2fac095c4851fe500ce05f80c3180a108c5f1918b17f6103c0198ba522fa0c6a061c12b058a030a095c53d0a6e2f8c600839d17dd030e5ef80bf00662e940618be3233609045fd40c3817e103c0198ba522fa08fc59140bf855600cc5d28039017e0c9452a87030e0e1c1407e86df0f3204ac09485210fa2301453c82c5233e2f7c17e830b14ba18540614a798556295438180fd0e0a1e640198ba500721c1c36f812b025214843e88c05017e0b1415c8bdf17b60bf415047d1817e076c3e8860b0c121ac4185832b17be1cc4156871d17b6454415040c394f22c8c2908033174a00e40618bf714aa1c1c3a0843522fa464a53cc033174a00e41558a7914a914860198521174929560198ba50072081c290c52d0a422f8c5fd836f1615030e0198ba503ea2954602878d14aa30143e88033174a0aac01c87070e0a1b7c3cc812b0ce6030a52aca55161529e638386df0252057c53c4b0b964600cc8bd8ba494f30b145ef4a5580662e9401c918517c614b452a8707040d29560198ba5055600e436f812b074e030e0618c00817f02fc5fd8033174a08f45eb48a98a7a46423d2c43320e11c7e0bc83148637090c59140c3832e09b45aa40bf80662e948c08033174a463401c82070e0e1e94602918f22fe2a5436f8033174a00e4155812b0252075c0fa8b0b06360c941938617155a22a453c8a55145e45440c381410e3e06dc06180bf0da1463e3d28c0522fe463c8ce919f85722f6c2f5842917e546761928a71149a0a7c15c8bdaa2ff46343d2917f1809466e207853108322fcc8ccc653232f17c430c517f881e14c432986190be22fcc20c917ea31f1e946028033174a463401c82070e0e1b7c38180fd055604a4095918f058a0ae45ef8bdb05420c1432984351525464621e8fa4a31f13045fb47d18bce463c5ed42ab820e04145f982ab17b51e960198ba5231a00e410387050f321c1c36f870301fa1e941568bdb020a179c150918b0c1600cc5d280390ab2182409486ab0fa11e963008033174a463408f8bdf05a20aac5f987a502be2c8c8cb919116a90aae192811b0bfa0aaa8cbc36f17c60e7c5f751958aee164a8c8c033174a463401c9191040e1c1c3a0836b23270d0c5f15191881e108c5f185331f49463e19285e10bca0aac08d8bf2a31b46345c350c5814e43128c6c2c317be00cc5d2823917ad462e211917e8067099c1658b8717ae0b045ef82b5059a09a45ed8c05006630028c4c5e7020a4624150871701fa1b7c3d58129061618228c4c2ff05fa41ca019c52316aa00cc8c591892047179c082918d05421c5c07e86df0f56408c094518d86020c0c839c12920e618228c4c4232311))) (q (ReplayFast.packedGroup 6 0xcac852873097bb3cb41d58da097b71cdc1954bd583d22f525ecc1cb01e51ce66f48fe70e712f5635e90b30e712f0e3339050976b18843234ba7974e39cc1ca8e6c974f0e441d38e7c974703341404b9f8f121e7c2e24b99873a0e946b9408d811a0cd25c9cf6f1f060e4c6e84b8f8076108c2f390188547179c08282a2832b04140ca433583f60cd25c5d17322352676289899c970b14745ed4b5783ba45725a9c3df204d1ebe0ee87ae9693147c83c4483818e43ea0c5c18b0905139e26884e68c5f18bc8b8442b885640ca59ec1db21ed1ce635e87389663033c812405d80ba2ffa592c1b9038a03e2584d1530472091c6844ac1811615bc1294ab1890a0e0a2a5c5490a961a9a04bc09701263ee252bc69d0d3217fc830406780ce074a529c2450496455a4b6c41d084638ca4a4c03304520894593480f89be033c0e9480d83c2058a3d7c4a321091dfe406880f0a311ca60ed81e503c223b2366c4d109aa2bb2352ca43017625b2253c3e7094e38b234fc5af0a31173e050848b0705151e26d91288a2f07bc07c44dd8b364632220c185038a173a1dac1dd033d0c6e0ed90a2858f1ad47bf41cd9bd20a543c787371fc507268cd8406832b179c15041938eda1eca02ec55900ba07e40518ba7058609045f0405d80ba17a45fc405d80ba2f9c26d84df071e2fb48bf900918060eb45ab405d80ba10cc5fc8bf107122fb43bf8b5722fe0e94601405d80ba2fd40ca844109b6137c5f8919317da0ed4558847f21f22fe202ec195023e11040e684dd0d3e136c26f8559067e0f9480782f700ba2f9c1b6842717e2461481b84070326143400f82f9070a2fb41da8aaf14ae18940a390770891017626e82c7032a110419984d90ab2147c0e4805d230a40dc60385e10f5e294c31c910880bb0d0c39f87990e861b8439d80fd09ba136c19f900f17ba07ec1f282c71612133c212842917f2301c2f3805c858f137426d8107020a2fd48c08bdc839300ec01e80a3174d065620782c7230a07240ca831b0a8e145c62f4547881e461420c8b308637103c16391850392151c20c831b048231222a3c40f058e07240ca831b048230fa18dc4d909ba19540c0847a858f07240ca86cd081e108c20f90f9199907260ca85590a8e0724207811f09b2137426d82c70d4a108c5d1831b180d1a9620784d909ba136c5f38c5f0637101c81b80190a0e2c92163c40f023e073426e869f09b60c6c5f382c718bd0c6e207811f039a137434f84db08462e8c60382c7867e403c81b819305e6141c81c41c98a8e103c08f86a1039a072434f918517862fd40fe82c70d4a010c030831a8d4b31241258b3c8a8f065420784190a2f105487c8c6286370af4179811d0a2e446c10d4195832a103c27f90370a7a43e45604195881e45f4207844109ba136c0ca85471f4a1a9418d84068d4b1a9459e841b12922d22352c40f232607440e0824316a62ee45e180f50e522efa2a3c6a50a8e10545e18b3184862cf2560cac1199a106c6594ac18842105465e46a5881e46142a3842117aa090c5a445479792090c5a04195881e410a0c9c69309b2137434f90450cbe11ea02ec77d0f5e294c30582a10326065402e84b91581110622085470d4a092460946a589be137482584410a8e09245ec444186ce11045988bb488832fa403086a5058211025a6c73b06851a965f482f90d4a07440e6869f056a09741798284966308f46094b2584420c3c188847a8ef300ec1a1873b01fa0414150915114a5151e26e84df1662412c592444189ba137c621904b17c110361c38ca0866f10e488a41f98902028c5c2823d1715028e2f482cb03f2028c26d84df169a2e7c5cc9009072a2e4a0fcc0a3059609ac5a640a38ef245fc3bc80a303f210342208433066d103605181f9081911061d59193171d10361d68b98866f0eac5c741f981461de460883ab074a316a051c77909022e7c051851f182231ba051c4810ef22e7c2068cb9014630242a384db09be0df42b58c1118de00dc0fc873b06860ea420b8441199107e60fc8336982310ec8c9454789ba137c2a3854518210cde19b87910bd6179461c82bf19b1251e29f90428883110466c47798ef243e44a34779928e10dc3bc4c698bd60b541504c1198fa412c6014b7983d21af482c832e9293136426d843d09891de64a38b930ef20e4c5c744c78866131a4a3c94712911ca61da80df0e51251e5bc83970746320a366c23d18210cd619a894702121b325bccc69191610ec5bc4c69991631a45bc8c91809e41c2634c39919912de61c98c628b971e9c2e5494997320e5c5c9494788fe1e5a3bfc4db09be40222f4c4d90bd112062408c69231e32441c38ca68903329c3bf8b79071a0e94240477f89b6137c8048c910712330c3bcc43321f11b363a386cc8e53137426d84df128e0f9c4a44609a0ba191a2f4c4db099112066698c9080bb179c370852906621df4082860b0c12075c0c485e905460a84256848102821de43bf871d0e521bec8a8805d21e12b0626c84dd099e136c26f8ae31582051c8ad80c10ee21bda7e7c30d1f9d466e27f831a8d9f1b3c39f444189b2136c22084c48b0314e4843440d89ba136c26f837f06fa007c286840c8147136c26f80a30b020e12669d17f19a5464e26d84df06fe0df400784fd069103161ed89b68183030406286c6a14b) (q (ReplayFast.packedGroup 6 0x3ca62a9821e9aab3a241c88e7a9a873c842118dfa9a773fe4295852d1df533d667a842308323cfa67acf3108363ca2678cd3b19e233d420b8cfa9a7734ec21184191aa934ee6a1841b1a753a3620c8e8c9ca339441c58e52a4373b84774839d1dbd4866023842f23b539c68328d251ce233fa832d21920ca38ea90cc24304523aa290bcd25048233fa73cd0570836108c7794e71848608ac6874dd99ce2376420d8e78a42b0a344c2521395460a3451445af8b5e3fcc8ec51e184064782750c03b0846406202cc05b00b23a8208dc5fd0235472601c8cf0a26b149480b500387160e747774e2da26a38b2599c123166538b68e891c890e7400c4394e199c5a105c70c51e78d760cba801d1e70616400a908ceff1de20e3c7844fe59fca37d23d3c7a70b9142ce8598fe28b97172c272480186160bfc400520f83d242b635e90aca41b1aec2e35135a3a207840ed897e8e5712a439550778cca061c83b8678a0a71d443c24ae1a26a414c570520b87b62b22439c873102d3cce1fb84cc8afb0e4c799425b8866251a04dc6a30d4215f412d809f0136074a666c3dd03ce3332904c1dd1fbe43c2816c39922dd3d3e30384b1225d1f0e8168f4f0f860eb41d48f528e571ac40c5872b22dd33360568ccca40f367406e8d2ca40b11ac2655203898245ba900c69b04dd19fe25f867ea3ff13048ff4feb8d563faa8ffc18722d947f62c6916e9f573eac87851e58d6e4792519c0bd017628ca8fdc03f01692b0e1e98ac2a3f307840eb8904a3ef15cc2c951f5a22a0dca8f9c79d0ce947c61ed893ea3c3478401446098d6a182208dc11b0815441688291dca3df05fc0f841698de605a28f6c58d145d47ae0098021016947a630f895a8a430034290509f8d321a7484f427d818e09f28f3d00305fe200a8f2c6ab154d21ce45282fd10e5414625c9050a3c714dc2c951e18d461a840898cb297bb2f747a351df83de033c07c51cf8d760caa04fc09f239d3e6e2e08f9aa3bb1adc19545b9867616e28edc111027115462a8835e9c3b0e4c70e45b9867a16e48ecc0cf078d475e35a86b7154547561e889fe97c31adc5f051d3881e13328e8c1e903ba078c4bb51cf8afa096a5ecc1bb17b14736065815300dd472e1018519055243628cdc1bb233547264d481d713e9471e10081fd04dd2a1e54383db07a22a1257fc6b115fd47161c88f328b7314242dc51c38af60e028e0c0950126074a8d5c149235600a28dfc57b1ff946f644f83cf111d46ee00f8138a37310d42128a56a22306e48885181824612fc3579180a33f0c2c8cf51938376464a8dbc30b23453eae7d5916ea36b45bc50f4bc389a22f0c3d74993894606244c94e1ba0660bda5abc4b91c362d5a8d9c3d514452c8e5918646a0072024182886a8c13400c30f8608a36340fc1b951af854e46728d6c20f22bd345e68b8e438476390a8d5c12f030543ee18790faa3530ff42ff51a783ce0f5c27551718d56181c8b851a586e203da637c1d718de0caa8d1c12303c212fc3d68c6f8e621cd437386f318dd468625b9084a33f12dc39c519d85e60bc40a9821ea337072c07d5193839603e2840c4bf210116e628785b8a31f048c807518583fe080c1784645a0ba19128c0c1d7210a1e1c3c286e70dde31be6378162a2e345d48aec6650f8219da2a4c5490ad11a7e2d9869ea2b71aac3038642a2af1a8c35091299f7a04e25edcbdb0f75446e0238138a227080c19f85fd0a31442615382f285b718940a386990d3a1dc438e82daa1f70a9c86a507f8ab643e233ec1e3024641fc82d4649840207fc5d142db88920b6c1f2829b0bfd1916324867d0c8943e630f864696132c241229152a1971abc86550f78cca439e3038676a1c3077448250cb896a138a852c08501ed427e24d81c308b1420633b9077a1960672838c143181141661ba83b8a0a3444c8b75045884a126a81bc23d044a346a817d02f206d410e2b185d8a06f3a1c1128ec8a06742fc840502f847a08c47214e47849208bc11d8e468cf71aac303867aa04f0f3c49b4917922e0f3c48e500f9646190a806c3dd07a628ca801c6b509d53f2e83f84e49f87055c17b4fa7893610942664f918476377a7c1cf91047a3a2a65cc08519713dfe25b80ad1b793dbe0a384489c67048c3038b32976b050437387b502ce09245da4e1ba00642126e8c6af096242126d0c2ff176934fe73a823b1a7d34c66988249047a34126bec499092606346e14d319d0e08ec6a74cfd86e63366230904a99a71ae42754ccd896e427a27cc4f90c15330e31083050c8d32f635c8b9f09d519ee25d867a9973033c83a4cb3822e074a653cfa71b4636641c88d9a98fb059c7e58642834b3f0c8af41a383b61eb20d0c7770e5d05a60d081a5034505960b481a702c931be0d6819c98bf412c80682809893091c1168e4698871adc6044c3f861a26aa61cc0690441304e6098d3104623442609c249045e3aca608c245045a33f2604c1e121c12e665cc8e77073e35f2603c4b90e712a1e55183cf150d2e9e5d38e811cee0e3c7484c0380da087a5ffccfd046234225f3c06917cd298e0a1814114c52fe670d896d1c6d2fd6348869d0c2a197a5f8c621028240ba02fc06100be0bda5f6c6b503c613aa5f4c14121cd2f9e17282208fa3179c08287d08f671ecc3dd871b0e6e0b740d3832a97c3) (ReplayFast.packedGroup 6 0xe2c6608c8f087e04ac7fe8cb5197217941f980ff0271052e04c838b191d015627e858109ae134402a853b085631b41d2838b16be315404c812b1ffa3fcc62e848b02961dac3b286e10eb6088c5a383e2885714bc2158c6697a7038c607475f98e202d420d875e8447036c27e80990256317405a803f044601d45964b9789da175229dc0550a76319c2978c6d160f0e84630475f808e2e3229dc05518c20e84636842b8a762ec411e8c0e80ab2f4c02a842a8a370e74663442b88560e741cd8cc6885714ec1cd8bc7047a308a061c46b15c5018e26b84d509a211ac55c4055873e030c5e985810a06140427e851b099e10ac3af8417193231c4015803100761d9436580bf073a0e1c031853b173a31ec58c8b45192a01545cb40638a06140427e84cf160e2c845c18bb3176e018c5cbc0991ffa00a40858ba08ebf030c21584fd0ebe14ec5e0812b070e2eda3afc49d09fa0e741c38c7e88572d4429d839d16f9030e5e98581073e0e1c28d803d193213fc27e84d709a2301406187030e0e103c21186c90ebe02fc2158b97099a13bc58980db07c6170c60b4b13808e133c05a8beb0132024c04a81391626426a60bcc170256307a5cbcb9102562e5a215cb6d169610ac5b04cd58846109465d4ccb890a0e1c6474bd397a6160265dc4d309aa1344565846115a910be217904080ab135c26a805500c60d4463d4c99882e32ea5e9cbd3083a105c1ce839f070e32625e9c51b073e0e6c1ce838717a6326465dc343212231c264cc4fd18fe14bc5bb8cc1191e04ac65a4c7f998e2df464a812b196d31c626984d50bca0fb25e9c03d17a614bc29a8bd097a700f45e6853b073a33425d0c03f1fe60efc04c848b03a603c405a42238056011c5c6841b0445052e2f28b110a06140426984d507e60fb407f8107081e2e340238029016a04e40a58173101d2e0604c8028968f170460745818b022e8426984d5168e31c401d839f07360e741c38b811996335c64c8577025632ec083841907de1d1c39f83430a5a09ac5e94b4786d60db45a38cd50b022e849378cbb18fe1d2c3a39267081e251c1218bd2a4df49bc27e853919ae0e941d0838b1702332c0958c98a4df49bc5c0804b244d49be1d2838d0746335c64c8ccb0aee10b4558800f069149b62bb8ab0a4d7024c04c8fb6817f135c26a80bea4cf134c26a810707dd31fe26a836d06c22d1c8c38c7e822304440144c3180b60d422c0d26718e216045c08c3117a614fc8438ccb074209ac66b4581a4ce31c41d283a319ae1604665526988763242618d26718e249a45a3836f19aa08f46185269847630c2933c39f073a2e041368cd6a4cb17ac150510d99a6443422552638d7213a2930c69b1f6d436e2c790da9f9f077c03a8fcea4bf1b0c2d584f1037a0f2a8c1c52b2305497606a822081a33efc06883808beb17e42fa86a681a303447dc525b8a9e0882923c5ef0bda1a9a849c07508e22712314c0c72125099685486c304ca491a313c6290c4e1462375c3070dd5496613090a8a4af0a648f352558d861772375c075052645343758fe2988b1ae4622525386ae44fa928c6b307c231143c387890f6a1e7c31f86850b9931160f383e109d530ee1858fe296b731145ad839f1875493e10782dca49b033c1b48b308807100c24d5247819a145a6e0cdc1248e090411a8e3aa2e745cc014906d00c20a1a759c22504723aca7e8c1e506593b9e0a68182824b3f440924e2f9c5e3db26fecdfd1dea3c6c2118df69b833b9c6e08e4c9e273c4c77b84191bf1492e2bf837ca16707a4859412d8d321a342ed4127825a00140935249860e0bec4cc51f98d721abc55551b3851a46ca54fc4ad153d3b262118c6496a708b41238ec885230a445a951358b0a44d28f2c6b523c9475e0ef91f8a2131acc8eb50fb8c624422601c63121f518be2ab8c0282a305443174bbb83f62eea4c1c6ab1305491e75482271cad37061158e9c93830c1c18489c09b6f37046db839d074a0e2c6d24da39b46491c1ce83a51b31491e6ce83ab1e4d368e79e8f2f073e368a922c38b1e49490e1d4839b1b3949061b885d8a47f0e6c1c48eeea45f08ac7554db79b6e0e341cf8f529b6f36b41c38db6a05f40bc9175237a46e2a1a91ece5318ca3bc26eecddd1c5d1e9602287a4a2af01048ab523b82ce1bac194505780c23ca27f2c6990d3a11640e184969b670e3c6d94f999aee0e1c6ba4e2f9f32106471b4ddd882e108c6ee822b1c5d3a366ee8e8d1bc5377620b84231bb939e673c8fe520ad48e66c9822b1afd48de14a88b1079e237291ac3a307523bc2919cd911e120e7c77a4dfda46637f420e8df0a467108420f8efaa4630a2414a8a3ca45f394c785822b1d4528d61448a3493a70c244e9522d855a0bda81bd03705f60c2453545538aa608723d4c7a923cd48ae52783011351294652883011355484e007914e9ce3484c14482951481172e35c85ca97ff2ffc7385229885a251a5cfc6b9173e13a2913c4270691489668e8ee7046e3a72637c12318dd152629a8548a41b349c1218e589ff73b2c7fd8d508f531ea49065037954a0c0c5274cdb9a0e340c1d48cda97ff391c81b8bfea44714a474b5221851a0a544264e099c06384420b8e08a43f08fc687521d8a563c827fccd45070e0e746a44e81870e0e747404ec5870e3b1279fc0cd2065)))) (q (q (ReplayFast.packedGroup 6 0x13ce630839d073e331c1368b7088a3134426a8acd097a28321f1c0ff00aa33041cd83a318ce41bc5bb434f87c6134c26884d502c22b8c1bc88c700020cf407f805508e211bc4e28aed033606e40de8ff10d3e14641ac83ca833713542688a990d0e06ac34084d509a20c2c323855d0f7601c439b832f01c643244ad416188ea11cc235800107c603fc02a858109a613540b086c308a20d3c0cd8ae715e22bd41bc84bb0b1a164c66344518d0e06ac26a8ad1151a11444dd416188ea11cc235800101fe1a1c0d5868109aa42740b08ad1151a26ec4a8830b0c8e15743dd80e3169d0586000909d08ea11cc07f858109aa0d3c0cd895f142212f40b0419b89aa181c4e5830d03350d3e210834f06d633021f1c0ff0d0e135c0d584d509a22ae454183e3157a11d44d9845186162f821f1c4d509a2135c2398ab8869f108c2108c6083371a1c0d581b50d022c8a0a5c0cf0795000622880ff00aa160426a84d10eba12143b0814b000e0004598856707c60d3c261847112b62bb44e2909303350d3e26a84d1159a25445688475069e26ea1f1c4850296159c3b080071662135426883e30a8a2bb21f1c49d09aa11d43a481610c0e272c1a7c07503370c342ae4161836206ac0da84d51422272409180ad033601d40b0400789ae13542688ab900c611cc5578abd0c0e2afa000c58100aa03fc3ae848502960dac0008c5d073a0e7c1f140018b0203fc3ae84850ec244fc1bc805502960dc41b5848908a20cf426984cf09aa17941a780010e9e1d2c36a874718e20fcc2078417000a001c0848b11165a30cc5e9807702b613cc2b0854b09da11ea279c20306e22cb428c856909e619745f28233187913ce153821c869f31443af8b2e8003135c26a834f06a213cc000805b19322cb20a5c76109ae135463c8cb502960db46338529082e326463880010e09052e65a876118f2135c26a83731686052c02d8c710e0b1c141a8476186c20d9c1b28b4318ce32d43afc0310a5232623aec4510b02134c26a84d115c6030c2398ae70eb7181c574474992c2181c4af46e181420e0a2aec687035606d43408fcc8a3b1a741de845889170be422ac3051fb6299a228c46108ba13321f1ccb704da2db2111c00f2375052e843836b196a106c5cd40ff8b02133c2ac814b0b7e0e74111845109162c441c583a518aa2d7c04c82bb18ba03fc1f1845308aa15fc2bd86a709da0d5c26b84d108ba119455991430c0e2b1a22ac45501322c442678ffd016a2e840248b2d04862ec21f1cc5501320aec62e858509aa13441f18ffd1fe60ef428e84c30bb22baa28ec4d509a214745668aeb168e15163038aee8a3b135427784ed162617545c6841b159d0f8e282857b07c60de4290835e87c7134c26a84d115c62e5c57242bb889a10942428ab10a1a101207fc39d0b7e036c26b84d101fe1d943ad83e281ff179404c833b09a6135463883f3081e106c07f8109171a30cc0238203057604e4014807f176201b4596822917c9122e1b0822288a3088c1b0814b073a31841d0814a8447052c1ce8223160e052c111805509160e841d284510691122e111814b00aa160420783a1074a122c228c04b16e1088e0a5839d00aa11446288433074a088a228c14b0b7e0e2c2c0839d0a3a015426b84d10666151405f874b0e921b2436587470eba1e6c1f1855d074a036c22886e10866088a370cc5d18aa2d7c04c875e88a31474212822318aa2d7c242812b023632ec2b58c330c0607ec3c94223a2fa3e944a382228857012c5e640c389a6135426880c31595052e215814b08a114fe2bb8518829701542c0814b081e251c648917d0a7e106c210814b081e01541a4800f22fa44544a386e08a7f2c741218b82829701542c0814b0916003c025804500a20d8429f8c710dc31b843acc23d04862ca2370cb5117822f1c1c6926d176d14fe3b286cb017e1d841218bb289170d241b08433084e31dc65880bf0e0a31c20a5c58100aa1354268848b06920d841b6846b084e11742378aed074618f40a58c710eca1b2c05f87611882090c1608bb28297052c5b6824304d62f02245c04b008a01441d1822384462d42228c42b00aa16042288cc70dc214fc3b286cb017e122a370c40f08420d240278b9c8a7f01542c08c71196e109c1a4804b07462df2228c42b085f10cc4a386e0885710ac1cf842b08a2160428e842f082e326463880310eca2d1436580bf06ce31ea217c42f070e3252217c39b06ea32dc6638c7f090a14342178cd5173911462c0839f073609b41c387590aee14745b8845116da105c64c8c71006214fc3b24451890a2ac4007801f013a028458184cf084a32ec203842308a22d2c0e9817323b514fe29f86cb017d1d66136839f16c914fe5b08367163510ae6368c0f047a09a45d8414b884e2cea02ac0550a7e052c3ac842b1642090c5d54bcd813202d2590c0551642052a5a3c4d709aa134455c86cd0b561afc2ea4b218a7e1d64215836d165110ae2df84d709a20db411e8b2101c610ac1f1476186c22cba3acc5390a7e1b865e8836d04862d1229dc5c31859122e1b08c7a88571d6436480bf06c22eca111c2431635052e02a853302962ddc2998539074a33420a5c055009614fc2998bcd0a72334427e858109ae134c26a84d1185217040a580b501b60f8c3ac87610ec61c243c68b9b0742) (q (ReplayFast.packedGroup 6 0x22a4245874e8a7716ac3f684730c31122e0008619099e2cfc2d5924716221d6c1cf811f160609ac5ef40c388c20584061909d02c2122c26a846b12a1122e27881b9225a05840df81bd0002133c26a83df08d622e456785ab24be1fb492390c11f6d0f0e23a82a189a6135454b830b1385058624586390786103c00084cf09aa14ec30c85ef0bda0a840b086a7064a2a7453282ff0e09058626a82a107860584509853b000216ac8fb8af307be11d44b089cb213a048c16788da85430004207848b0c7214ec30c85ed0be217bc2f08bef02c20f0c30086870d06134c34084d5054212ec3c985ab23ee283c2c68675196e30dc3e3810908ea1ed41f9897b0c861dac182871924c91e4e34384cf0d021354353832513da27cc4f2842fa1ee0bfc3e387b522b50a86000840f091618e429d86190bda17c42f785e117de134c26784d5085e1a9c0198b15161a04241f9876b0e320a8416ac2d50e0b0b14587466b874a0e7c636442f82c216ac29d91f70002103c24586390c3217c41e186010d0606c40d5868108ea1d8425f80010c0213544e389270b1a0dac2178cc68a77000429b853120260f0c26a866b1426283c2c6853b19a119ae0b0847502c2258c4af80010a6e14c4809853d0786103c26784d5138a2bcc4e586890f261c14091837b090a1e6c33588db09de033c89449c5800214dc29e86010d0606c40d586810d1212143b089278d0606c40d5868109aa271c2c689272101258e00081610786180434184d3036206ac34084d515d211d43b089c292bf257c0004161891618e41e1800109aa13448e981611419257e29e85370a35058626a84d115de103c26784bf162e05842d592470fda18620b0c4d509a22bbc5758b3f02c1236e0008b9d074a0e745a588a91719122e24584d10786135446d89c508f21b32493ccb7083231b246dc3c30916000426a84d1141a135426886010d0606c40d586810ec22bba245c3c3091600023a5d11d22d9122e23a847309aa28444e486010d0606c40d586810ec22bd21e1c3c30916118426984d108ca2bda245c4d109a6122c1e1846106ae033c4b18467081e0004300868709a606ac0da868109a227343a58601198a046c7ed82f900ea31f2469c6010a7a14c41b9846700e227341868c7c8fdb14dc29885d4878711841e1479b8cd631b405a839f16f9115e1978bcf0c810f0e1e1848b0e92115c3158637039e133c0009247019e103c52a84670c3200043008687035606d434084d10a7a14c42ea8373224201c43f683df124e1e6c47d47ed94d21e6c4e844578d2e115c0cd4749839e072c26786a706ae116424783c487871a7424581cb0786116400085f1067e0f0406784610b56134434487488ebb14f428d442f885e3342245c4610916103c000846506ae40941e58b3f0eba14f430c85f1099a3f923aec40f099a146e3ae851a8f530dec19e8fb300520ffc28e479b860a31f23a7c4cf0eba1d3c3c9cb11073a2c62335ccb718da10641cf8b9d008e2df22c0cfb70b021a242d591f70cd51d8625f911d0cfd1d761cd83a118d91d3e35384890a37146c630448ba16e1d7420780010c021a1c26981ab036a1a04268833d08c2119c23283570e9e234c57b89cd0796046c34f853d0a620dcc038848b18f91d7e298861886bb16cc1ae83ca8ebb0004300868709a606ac0da868109a217c43a7475b8be217cc2f084d309aa00cc58a8b0d160a04241f982c30ed62c3c38c8c688e9f1184233846506ae273457b8cc50e97299c182900f0246285229fc33d0a6e14fa382c39d0b7e319a344c0010a6e14f42c0866b992a0e1c63643bf8d1206ac18483be8b030e2c1ce8c5489e7063401443bf852a1ea20cdc1c5077e126a003d0eb065500062c084d309aa1344003819b00022b8c2328af70c0e2be207fc3c5078e1a7402ac1cb08b1000600080ff0b0213cc02a8761078a0f1c34c81c50935015627980010e0a0f1400084f30e0a476419f800700aa13442d5866b07fa1d2634f88db07be1fb2335c4d509a219ac5754705833603fc2c0836506c2319c20e8ccb198119ae26a84d123b20f7c4ad455d878a0f1c34c91188a8b124c24a8699224913ce0cd80070b02135c26a84d115722b1c30384651589066e003800100aa066c26b84d309a2117455988bd15aa22fc1ab8451213e0ff434f419b800e000407f80550b02135c26984d509a223245718ab9118e2b340cd86990d3e0fdc3b0849b038a0f1a0cdc4d509a2001c566846f15da11c44e284d71572000407f8fb7037a066a003c47308c2160426984d5000e2b9c3ad80c2800f11ac000800709e6151462a839b191115161c3838918c113ce00080ff00aa19aa003c47508d6118400080ff00aa1604003854509e61574335cfa506d62ddc1c68c8e8abb000407f805518ce31541b2838b078a31b42d591f68a8b1604003800109aa15741b085448abb0f148ec85ab12a20f7c567454581fe16041b287611996319a279c39b082e0e7c1c3842319122d945c89219190911461e28fb7089a0d740e2834f09350f8e84f83c4869f19a4335851882c316346634001800203fc1a78cc102c20e6c6334161869e058407f805507c62ddc22e906e87c7000407f834f074633021a7c34f07360e841d183e306d609b463643e386d62d7a1a7c36b000213ca0b0c00102c20d3c1f1836b08a2) (ReplayFast.packedGroup 6 0x31238cc033163e08bc5d447058d6206242568c8c8d9b18c415382f68d130e443b3468787620dd41e446838d5a47f2340c5532062177233ac3e10f4e4002335c22704523472328d21f1d3918ce35c8c4507c2462a30bccf51c11184e77d8d97073e3c3a308c33908aa36da306c3a3074236b22f7c10924c917b62f6908d1cf517b61c6839f1cd917862f0839f07563e3a2f0cf6b074a3d6a2e0c69d20ae0bd22c0c57707050f8e14483e28afb15f46cc8d9d070e366a2bec57d1e4e0e34792457d873e15f2206c39d0819115e22b91c68a8b147c911453b873e0eac744451d8a5e133c2c9451b861230fa279c9d7060e2aa2267c50509fa15a2245c50b0a0615a222bc5110a06164a22ac50f0a02164a229c3270d8616b43534451864a053c659862d05e5113e15282ee887b10f45ae8c0d006608941338bae887b113c21e8c0d0066029c137822d1749113e1308b5d064e1a6c629843d073231aa21ecc0d04d22ebc1128032881b0d043e7839f0736372a1fac1e103ca23ea1f1c2fb041e3a721e1c3c3179209a41e18bc904ce332465083a516e50f0e1e183e306d6318a1f1c4df07c6136c206900919150f8e5b98ca107c60e7c63143e387c62d041b783c287c708ec61243c3890208f461243bf87b6498a1bdc10708360d762f283f085ab0b5470084171bfd0b5621184191e450ace29c9194836b012c05a41b1831a04720d5c4b903ba44ba0cdcc451fce495a0b0c7770edd055683085dc81870774855400182aa11ac0aa80c30002180434184d7036206ac34084d508c211d455f89fd155e1d844d941558186135c26884d51572119426a84d109ae030c55c89ff02aa000434381ab036a1a0456282b31566066c30085f308ce26d40b0918e8567030c26b84d109aa117455c418f831e13ca150c03f1701066e26a84d109ae2ae422e84650c31058617c83051fb629620aac689000214dc29e84fd01863ff40aa80010a6e14f4335415596fa0e745af4151a24619da07ac6bf0c31030e00080c30ca20a840aa80f50d221a3434786010d0606ac34084d102c210e4214843502a2125c28d833d06f2070c0e285370566117c1ae851903fe080c46f889d11c620e417b88010982066a159c4d10542103c00084d5141a10f457741618002030c32880f502c2186429b85310bb1058600080c30ca20a8426681550186000489381610a3614dc8ca416181ea058400042a182aa03d406180010d821b0c276912706f2478c28d843902c314f430c4155854205840aa846107850a86061815502c2134c26884d515c60be4348868f06ae11742338055139a046c22a416182aa18e407a80010d0e134c0d581b50d021354268816115c60d5c22e88d30c3105860aa84d501861b0c269846115ca2a5c0b0863901ea0004300846b054218641598537189d058600086010d0e06ac34085bf0b82115a0aac0c302aa134c26a84d115c61b04573415588c2030c00084d309a2194457b40f581861a4434780010c0217cc2f8815502c21b0407a82a18d1e1a1c26981ab0d02135454b8ae7185e13542698a9705f20a8417f90d514bd066e33b90e923b90586268815509a6030c3478691000217c426a80f515c505560cd80c30d1a1a4400085f102aa125c0dc8161038a0f2c0d5868109aa13441b0851b0b0a0d5c85c8acd15de283453f895b097a44ca0cdc0c30d1a1a4400085f102a2055424b81c5079613fc361919506c2146a0b0c611000105560008435099a13b40614151878a066c7db40ff815a323207ac35700ab01541e540c380020efc1f185f101860d5c07f40c380020fd4061816109a61344227800107ea10d41bd800107c617c428a8513077e030c0b084d105aa16ac1de83c10a3a2b5c0a881bb02aa3ecc1ef89530102436407a42d58be6133c2689247064a00cc58682d514b50f8e1fa83bf0186058400084d108a60f8c21a88bd09161a7c22883790a3218cc3a4835c89171344061816100020fd421a88bd08a60efc29e85370a62404c56b868907be254c067835706e60f2c03d80810f510f8e19f833d06760f8a229c3f50186058400084d309a2113e21a8ad487eb134c06184d107ea0efc0b0845d15a90fd61df83f50a8a11342ae43f5877e0fd40e283c10e921a5c227849687eb0efc1fa869906ae0f2a1fac4cf00020efc229835d06f20cf424583f50eba14621fac0c302c213441fa448b899e00041df845306ba030c0b084d10a7e0fd61fa88bc88a717c424b81c3038e147492343f5877e133c1fa84970386071c28e86a708a60f2a1dfc0c309aa134457780c309a213545068001077e0584061843d858a13542688acd0c2e2bb454c84c10612312a1dfc0010186058426884d5159a0efc3088a0d15de10f424e88c70c021a0c0d881ab0d0219dc3e486f322da067c4ad839f074a0e34598900b18da31542a6853e877f030c26a84d102c22b342698ae315de000421e88c711922bac2c683df12b6033c2c08379077e1b3430686130c4e1a7c8ca874e877f1354268855b077e2a62061c001018610d423080c3093a058400086010d0e1a0c34084d515a6122c567858d0cea1f1c23a84730f6a26ec568864306162a32245c46102c21354245895116620d94805448b800216ac3f684d502c211842698acb140a030c26780ad0a7617bc2f885ed248e071c581849b08e6))) (q (q (ReplayFast.packedGroup 6 0x124c2ae882703861a5c418917508b20edc8b3883482c70b1c0c2833b067e08dc662830503c61abc19c833b067e225c41a8143229a058c038811f0886127484287870f6a4594323430586160a4211bc87303c61abc19c833f0c86110c24e90850f0e1ed411b83051045190e08f81630282208a11bc71d0d5e225c4118647046e4542163c843058e061c44642c79036078c47586b50c861274842878f0e6e1e1c3da86e70f06117440d82c711d61ad40f184d111a21d544338441061630ec8a6824921f11d5619186d30176031c44c464390360b1c47581e3030a0ce419f8443023e210c32187870dce0c340b142c786760cfc0a181410ea906160c288eb1036180416382908c871ad40f191a0858f1ad40f1833b067e0c2c5ed8643058e128e3108754830b180421a8185088207a425188110ff6225c185898290230cf419f8c07097206ac18586610cc6124c40844a3867a0cfc41f84b903561984331849311ad061621a860109c20cf419f81850926128c14891d11bd21e143c7879d0e6e228c3d6884f061620420c2c60109c219840c2912d094606aa44bc33b067e187c3108896830b1a6433086970d5e134419d833d067e06140e181c508b20f3445584b90ff620fc40f88351062078c19181430c3e0d6a455c6610c0206aa1adc5a306b5228e42788d6913f47cc3c241ab835644bc0f187fa91331fdc1f588b6912b20ec18d8884911f033c1e6487b85320a4243bc3d50b362e7a435c0ad0fed1e8e1bb87a2909f198c3588676905f44f418b47e78c5a0bc21f9c4d509a60fca3bdc6af13251d5643b8cc511a1120e45e8dc087d70cec19e91d8852322ac417875507d61d54148845515e2223c241877b0fce45ac261889510f6110442785a309ae130443591708ef71d54148887b0b0a13040ec80ad219a1aac1f547558522115419d833d152e1dea148c33b15da1d543bd82911662228a3bdc89f03ba1abc2608441109e223c8de84e90f061e143a986ef0f3a0ee443d902d21451d56576889f03ba1abc26087e707ba13a43c286ef15a621ea148c441109e0cec19e829123b21f9a241c8990982110442783770f461dec3aa848307a60f443f388a3240a45aa576c0230672005419e8aed11461b0c6db80b522d617642ed8023002a0cf419c8db7016a481434c833d067e126c1b8911095e30cec19e8a9695db1104427833b067a0a443f38aed23b2223a576c441109e167435684c109ae21ec34187c115da45d2220cab9111e20bc45584d70882228c2cd86ad10f61994260858d0d060f443e088c722ea227c576c86b07d51106220882f04ca227c854825111562bb47e9887a95db11041328ab92379128e40484a310852ba636b878909d12b9e173822095cb1a741414ae386760cfc0a0814310de331446448ad86ee22b2565c6b509c523567c58f59114b0e447b944a38946239244bc823198a20d2251c4a311b120de359855b1f9d202640484ad09722352404c83b094220da220c4410b5a2b12220c87b115620243f38ab9111e008c00a833d0cca20bc05a81d9015a13045698db50dda0ddc3908441225a2262404cacb113e1f9c45588a5093a0c7c55c888f017a135c19d833d067e1994417818715a61bb439087750da6062c09d88990882126c34b8459112e050c4044acb8fce2ae444783d303ce2b2c24e887b11561abc27487850dde20bc569c0ad214521ae19d833f0c42187c4358cc5112d2b4620b8f7095972ae444787e707a6008c00a882f016a3dfa562c45500460ce400a833d016a36da452c1df101311d440443eb88e622920a2c14507d6112255fc6d901cd2af636b878918892ae62db833b067a03641e647e185260a243f04a9d8ace0dca54bc5ab07892a0e19c833d0f85172e1ed858d0b9529a67d6912a94cf0c1c60343f1a1220fc252fd0f1227a068a247c6a7091e297a532c6071c5d297e2fa840a94b7060445e4a599c5610647c34a5587560e4c64948c78972077484548bd917a312446348df92be249c1c98a55044a237a52acd85047a35b2509c48f088515ce2b985750d4d0c160a083052299284617882f52396464a507c297052a23c2502c97305262aaa4ffc295127127f61498aa293db16c428c85791f7127965048a9113af2b5c6038ade939715cc2bc90ae938f0e741c58e6c938b23f414989aa92e325c414b8295128125c64b882931551270e4aa8293152117862f08dcf0bc2270c6df49bb873a26ea4e1c5e1073a36aa4ddc38b1ea126ce9188a25051a2a424bdc6bf02a9258e4b1828b051224e24b1ca25052624624afc95f1c7e08c473a495f847a089475d4927924e08f41128ec2924f39fc1188e4091c70f4c54247a78a1a1e9a46fc2311af51ec63d888df05160a2449f48df923e0a4c51548db819e03241c048d39ae20e7c73248c7917a38f41188e66917b08f475948b984623ac2454c68f0d3a177244ec62f1f5a42547ed904a907316ac2a84801852e46323f6c6bf0ace420a3d4c14d187118de31b8fc28237121408d47a784ae16d23cdd17b230d1e4e2bf848907051dde244924a8edf088481880651f711d9e242840a8ebb0a5414b89428eb71434205474f887e088a3a4c6c30bb514f627f8592835317940839072822314f41a440ed80820442073c0e7035203b237dc32102821bea062c0c513a20f444da40c5879e) (ReplayFast.packedGroup 6 0x11e40e388130fb2205462283e103ce21ec35c87891fea1e7c3ff8ab91016062c2cd911e885f071c21784a310060bec148442f802a11cc14880150c5a0be428483eb0946115435f87ed0ace10ba251c479002911560e38813101620540f483d5052a42b2217c65f057246721e6c01506720cec54e43778d3a42ba19ec4650029071e1838290831702f41eb9067234d031e3358650815f11cc00a40278c5a0bd2011c6af2109005601180c7015e144c01385010672005419d833d03160f340e38af10c320ddc446887d0c0e3d2c1c3842f08ea106409c8e2486ef0f340e38af1004622141e7887c838f071c0c58339067a0cfc7a68f7106ee10647bc82cf1c410dde19c833d067e2b447a641c78316008c06380af0a26009c2808339002a0cfc0e38619111a181c7af8f870832128c71541c7818e008c1bb88850d6a062c05785130a020ce430c8611111a198430381c71ebd0dde1e68af1004621f4011837711050f3601183cd110d10be19e833f1ef60e1c7c343cd879a062c01180c7015e144c280861908aa10bc44644a388ea04e2246cf190d123c02217c6070b1a3c821e6c29505210ede6d583971ea1062e01180af10fd008e0578023031620ca163d16f211237a20e3c4b5070e0e4444f90ca83572e4c6dc8f55073236ba0c5c0c70046062c0d584bb0d56225c411842f052106ae0c584bb018e181c2898501015e18640138339002a0cfc0e38ded027211d40d541c7858e0cec19f8cc5031612ec06386ab0cca008c18f83b7106a13540e387950b2a0cec19e84ed078a1574418883d0b46207c13285dd08ea1f742ac8fcf0ff50ede05784cc858f031c0118896838f181c355915c8357008c063818b107602bc41982910cca07a47a7418b8046210a0b4c4d706b5008e0c58665015e071c26583cd0a26140430c80c7004600540b488bb058e0edc0d580b50f4645ac37988c10f921a0a0d5c33d035636d457888ac876f029c05681ab22d61faa163c18b018e1aac0c380af117e07748288b570b0a029c37c41698d560ce419e833f0c0e3e047cb8f690cee0e4c20c81690f91062e05781c709960f3418f80c7058e2364333848d11ca1ad41db8bc30f0616543ba818b116e128c3a5448d815e231446c8027002a0cfc23a81391036048c253846111a1071e0e3866505221d5405788c5079a031c321847510350f3626084bd1189071e3aa80c7015e0cec19e833f0b72071c34b869d0936124c0e2849d091a0f3433d8b248b730cf419f868d09da124a0e3c33d067e071c896849b0d32123424e84a3018e02bc2dc867b814e19ec3d786ab0f461bcc3e486770d06181c46047af863e031c16388b711d2135c359859b0d161bbc3d1c31b052119ee13685da8b7306ac88b80f6891b144c28080af0c32031c0118339002a0cec19e80b503562bc424687eb0fee1fa43038db11e960e4c1cf8f78891b06ac57880ad093a061c2898501015e18640638339067a36dc2c2916d0de61f2424688c50d5645ba246c33d067236dc2c2833b067e19ec45b83d31b6236ec20b8da6838f1d540dc84f1004600540e380b50eaa136c0c38339067a12742468db7035616142298291018e1adc0ed87e1191a43bc43541c7838a1d540e3826d0a2d071e0e3875509b61e8c24686a7093a031c23a87af0356029c2dc844103b60c6c3df91048f5f490488847a3837213c43aac0af06760cfc2668611225a1a5c33081c3038a11643a590c308f51d2e0118015016a1be42c28187018e02bc3aa88bf11ca1fbc25e86ab0c0e1d2a3aac1870d6a077466690510fed1be605784cd150519fe2ad8be08c871adc1858c6e8abb0cec19e85950b360f1441843e787ce3dba063c0c711c220fc0ee8643015e230c257833b11d613346e8855d0f061e1459887750dde22cc3d188d7225a22240dc81c52146029c07c4643818e238405788c3095e144c28080230672005419f87f30c3220fc05a84cd015a36a46e284171b99184619e833f099a124a063c643111223ac41f81870522076c3088af11166099443180c70646135c05788c308ea118440b88cd0df219fa321c61115e222cc3f983d30046005419e833f0eaa190c7b88393016a36ea3aac61115e222cc3f983d300460ce400a883f016a02b46d34643815e230c28980270a02005420b841908ea186409c8e2a8c2323ac47380af1186144c280833906760cf419f858d0c32115456291d911660f447c98f5d082e3e122aec0af0a26140430c88e7015e230c19c833f11d6115425d858d1f2a3d9c20b8f9e89470cec19e888e876f1ad43d743058616310a163c33b067e187c2514237a2ea212a0c2c289209d02be23880af030a11ac41d4185815e061423588e483570cf43084185815e11ac14886b103b6130419c833d10262384185832b0e6a1cb439786f30e421e74442889521e245bc05382510b0a329c0b1c2c104dd02be0c282c702c612e435781dd210a1e143ce86ef0f061c842078291180e467c444866521460c5c83481ab1f8a02bc8c44185858e058c25c86af03ba42143c286ef030a1f645698806830b06141f5880a830b12e435781dd210a1e143ce86ef0f061d4c39083cf100e428c878916f0d0609441cc8815077242a43ff41638ff620fc0f182c70d5e1384268833b067a0cfc0b186e30dce1db43c38bed210a127444b8809225a)) (q (ReplayFast.packedGroup 6 0x16d600a85b48c8300547d84149802a0522014c0150051146600a85188c4b2c94052427f84fe09ba311c62503fa07fc24186410586188a320c1fd03fe120c1618de48c4b07f40ff8bff00060db4312820f0c5338ec6328e9e8c4b07f40ff8bff06da189410186410c52395c7258e5b0c56393a320c20303fe3aa474d8ead1d3e18ae0ca8ebf169118a60fe81ff17fe0db41158c651ded18960fe81ff058a120a311cdd5045637e2308c0390bce460a194c1050bce32fa0ccc0030646080c0ff8875111621043fa91d7114e18dc0c380bb0652233c0cc87348c0b21d42e688188c03080c0ff83110fcd173610181ff061e417a2e3c1050bce2eea2dcc1e124750176019805d03a516be34c85dc858f1ac4163431d83ba0c722a2c2250cd5066e0f4819a85fb145417e44d992921c62229c52d0a890fd60f483f4889f13642294403829e113a0c6c18d0805161e35e91f88ae300045ca455d80023162289c001166d143e0008ca48a13000464f4501800230d2251c001177911de0008b6888d30004654444780023202220c001193510be0008cac87d7000463a43cd802a09c4001906c87770c845f8433f86022ed218ec6af20a10c6e1a08ff8862716bc0a542fd8c62267216ece4720c90b660eb8fea85af1adc6d0429fa12a317a129c3cf096a22d2109c0c71c7639341198cfe84230604043420180060a2414688a083e713c40dd82f6833f401c13d419d8d623f4459e87da83331354898416589ae1d4c8ba86d3088e0eea0b0c28903b643ba0a8c55b0b9904860b087c48007000c03fc64903fe08047ea91eb08ad006e03a81648007213440e81db00060c7410181ff0242054403f88590d8621943588849030e006c2c2826d22de145c8ef91930f821f2c05b88510e421cdc26b831706561b4c17c82d705de211200dc0150cca21343588003103a076c18e801b0a0614440ff850b238e3f242ed80a710a21a742ca831b09ae1bb437787210f2a1cbc18b832b05f20b64508884480ff21940a88121103a213442486650332029c18d86f500fd0666001881d238e161446383cf01ee21441b38b3082a30484426881d03b61f7c8f580ad10ca1ac442490cd0b0a471a090c81d09822192045d1eb238d000e432884d103a076c0ce87ad0e661e7c39687210e6a1bcc39887b502a2217435d87d503e607fc4248187062e43c419f81210ffa0c3c189848b108a2184910855b053a0a7c31086410c0e18140cf80030b3208445fe917480071bfc38086df0e1e094c001808b025206620cfc5710b0e171a090c84d03b61eb439887b50d76080c0ff8121108a18dc188885520fe2182090c84d03b61eb4396872121e20c5c33281870e5e1e7439a86f30e621c7435d87d503e60a7414f814105fa0484260819f0cf23f140458ac11f461c3431186d104260b7217ec84d03b61eb439a86f305f90cfe42681db0f5a1cd4379820303fa0b4408f82fd898241a20cec81d10ca0544426820303fa07fc17c82d1033a1ff418582fd067e21820cec849030e047c17c884d03b6080c0ff813520be214c42284bf05fe067443086f500fe11dc42c415182a2207219fc7e71089054642681db10ba219430086bb1092061c33284c102a2029c22b433d87b612dc853407f83ba12e43c7802280f300540f5833d00f201fc86c910e867b005407b90750196436219dc1d71fbe0c5a19cc5b723850a462a79038846f00ec2949022832743e40c99166838f026486941258f1a00e4092418ba42248fc78083871de9059e0ee81db03b224f20a3c9c3052e27fa09dca0f1389036e1ef83d111e500762978592802b0054148801d052a0f6c2dc401585220054237847908e600740c5881315c622fc0f0829523ce1cc4373880d024620ea057c52906850076217818b002a157406d813b003a21c43f8833d09460fac23988cb102a23740a381e302ce1b8c373871b0f0e457c107885f08821af491b84ea803b005419e8567015e0ce42518291002a1afc2ee8595003a1424110906b03160a240e3884710b6215c0a0914d09a21af431286e3046e219a19cc0150ace1afc14890830fc104ee2ae842f079a0a4419e801d0a12088400a833b06722cc483584a308e60cfc437885b041e04ea19fc18b03d23f8c39886e70e3a0cfc43686e510050cfe0c585130a02143c284833f0efe46b43ff433f8316440219cc0150ace0ce419d84a3236104ee0c5801506760cfc45786290e261b9c38e915f119211a43158459102604ec0f08166879b10bc438855d0316005419e84a308e6232c40a88dd0c4a051c8a686e30dce1c6c398861105b9036e06d83cd094640fa308c20f10be1e0422043cd879a184400a847908e60cf42ae818b1196237440a8625028e1bac8a684410dc6217c38d924e8c230054217833906762a74438455d802a11e42ae45b9831611522aec071085e062c00a833d08de11cc2ae83eb079a22c440a88c111ba298c0f183cf095e3f2c091883c8abb157440a80750fe1157603883cc894f31cc4af82311bb910be00a8311085d115635e90b2885f0cec19f8cc5085e232c251881502860a440c5801508de11cc46088dd0d7a19f441e442f894610bc81f83cc885f00543f685671d721764013919304d6120a1f3c62507cd071e14487fe83170054239842f002a0ce419d818b0ace11e48d8418b802a) (ReplayFast.packedGroup 6 0x14141af41498c82052418a4841862a1a843fa483f9d8a3af241ec31b1a8120ee186830713f120d675b83911d8119b62bf866c90670e046db4831864a14643d7852b233920ae2f38e8a904f274c4d44825856a0b04179480783d6201c8314823958e0ee45224821871a0e7c1c38d8c903b0bcc40e868f0d3a3eba40fc527243920763d782f290371ebc86a48199ebe3d5c70a481786e21be240ad1371f8d204e11d822f1c89204679984c8901b01ec868480b8196032440386f890131acc323452d8a5214b489a8e98900f04cc3684805855a0b0c08e40ed81da2f7c08c4131826200a2339cfbb0ce51a8634b86a090072a7c4fa47ff870e36d2350c5830f5d1a3600b86a08b5f1a342d747fda29227742608a448ff7198410d47f98f5e0f8a3f9c32705063ee403287f28fef019411047f5a45a0bd2313c5ad04e2000c19386bf0c4e0f8a24fcaa71516127c55047f389b608823f8c41f08211fbe20884231bd91fae838895a8fd3241c49c8953180e25623f3c1e311e11f968a487388fc711743f0c29f06e51f7e0c380c28fbb0d3c8d447db8832108c6e347d98232370a3ebcd631ad6105c6b347d59c3a388a3e5cd631ad20e446b247c589de07c23dfc46f09991ef63de841f08423cc23decf2b08463d123d9c41d1c151ebe31a86310a311eae1ed87aa8f5b15fc1f147ab87ba10c2350c01f02b1060e0de81cb0d42060a3d3c1bf039e03ea3d1c6270cbd1e3e0b5817303a51e06486893112d60c744b9477f9f7e36da3bec0a1229d15562aa8ae685d70834019852b05d615cc28c4775899213341a790448d9b1a5c346865e82f71b3418a416d82f605b42e3417d82de05f40e9410f821e00a23aac73705e91d2e0c784968e8b06fc0e780f88e6f1a3c34e85da8e671a642ff85b08e3f2474144893c834b18840d2471b85160a4c5134719871e0e6c20e8f788e2714bc8ca438d9b163bc41c68eee8e1f3fdc386d0031e0a0e1c77c414f829e04720d2c20f0606069237cc1bd21c51bc65f68fe718751a9e7b2836d1aad1a86097813307991a4e0f580cd03a517d610285f5047608f46ae43c3897e0f0a330c06900ca074a326c52920f11856211877d204202ba208c615082238c420e8e16882310442098e1e8c2b386471a4605a2922de22fbc0d9204917d672d8f1f048634a2051c38106fe15fc24b40678146019a2b9c0a30ae5123e051848e8bd3028c7e045cd8146379a228c0a308a1171e05191c08b43028c2fa459f8146491a2a5c0a30a9514ae05185f689bf028c33041198146046226dc0a320691206051864c88ff028c7eb443b81463ef21f1c0a30d4d074e05181d287b30be45298b09242d0f0e35590e686fb0a24145893a86d310ec4a3435d80c242f2072c0e522810cde27f85688147028c2f483c285bb14a45f9429d8a5225320fcc65d0e3d07462378471062907061848a5c832f1e2436b85a28147065c0e080a30a5507061c780a30712316a051c36b032e028c1c4838f18b6065c05181c107120db459c41c186d2065c05183970712070419b8b6a83830da40e0926903f107062408369032e028c1cb838903a207042078caf193a11fc08385e506ba1d8c3d58243170a2efc1608c4683a3109c0e0d11516d5065e8bf829c814714ac24080a31906170c60c40a381460db459a40a38902028c1218bb881470df405182dd00e207440e0826b18322d9c07980dd032e24321bed19107b2137c26d83e306fa0dac295cc570736320a1ecc38f07121a8434983d887c71a8434983e307120e3c1ecc3d918b50f8e1b4857719060e6c62b86a10d260f661b585dc86d30a7416ec2dd07420e5464142dd992e0e24655429d89b6137c804829d07420eb45b5429d96fe0e8c655419d819e0da41e541998912284a092c3d707b22b5a072c4e12415022e30a860f0a3101ae001806b0516080c0fe81ff0116222c3eb8879104a1ac459e872d0e22039443483e3041e0b141618e9b1c761ef47568de50a5616842cf85c681cb080c0ff86370b9a2204402814300ea0c1c604408b800601ac14580bb0df2022c420882b0cca067439887350e161b6409280e501d6029c8e38585074643ba092c0030516080c0fe81ff05ba01d42ac87f90b9a20841f1820f05f60b14161824d1d363ab46f2829d0249022e8f5808b114e01ac37c8003051602ec0fe81ff015a47fc378870c811701ac37c8003051647ac8e385850116199426090ee811747ac001806b051607f40ff80ad1ade35fc107822703321812035c06b0fea1f94358819d0fc61f6c397879d24061614045470d9ade431c6bf46f983ca076441546f5875a3be2331c1410b71168e0f380e880d7000c14487e480cf01ac033450b8aca158428c44a181ae00a20c4c189211e06840d142ff8e8a0d4a037c50b0a9e1534037802885af286c16b89e684fb168c13e42d78d6e0b5c17f86210f65008e33184a10f2a1e0c01145cb8d3a1a4432f43e7896a172a090c12107cd005600a897a8de700544f646ed802a1e9a076c01501d90a8600a82a0869f00541a7418f802a063a0aac01502a91bae00a91728c4f005431346e3802a436a36fc01523c11b4600a91aa8d3f00548e5467d802a1a7a33dc015237119e600a8a568cef00545c5466b802a458a333c01521e5198600a8fe08b6300542d84651802a4362324c01520c1))))) (q (q (q (ReplayFast.packedGroup 6 0x2c43408641113204b439b82f5041a0a943288215112a045c335806f054e158c32485db0d520a9c10185190536204c716882711560f3c27587830e221d4c13e833b915a287c4ed8a2f06762612409ce2d014e0a6c1b5921b1026221c1e787df093a1d523efc73913de1f7c537481387722a9c53989f5098243fc18b43b98512204c4318187144109f613e83b904a20dd42c148879a5a08ec7324755910e0e6c1d08f2e822f02c410180b30c820c9408b875491330d74101868105be225444c82a50ca20d948e648b1938e0e2c11d82251a2922be2b1869e91331a0416f82e30162080c05980f101de203437048958a561762433c017043d0d76156852b04061a048c980f70e6e176417a835d00c242a412a80810ccd14ae136852a8be717442e9854f1061045e10180f101de018408b81d28a5714ac44c8b308a5742942c886810406163c3d788950a56219c32f85f3002914ae2c882030b1e1ebc19285d10ba614ac8c986e30a9e0bd2433c0f704c642a413488950b221a04101858f0f5e161414d832500f602048c985af0b820f8c354866701921894716837510ce209c45583cf115e13a40acd147060e0562457c3cf0f061e143a9879d077222b45178159236922b61848307131d22ae4538a8b13de29bc19d89a4914f0c2418389b8904f209c183830d1549219e1b68775914e0b5c3ba84cd081e219c4698e62914f399477088a3847a3cea107d02f041e208244cc36701ed225634082e105be1644101858f0f5e1fd2446c6b51559045e08b8650910f3cf479383a71e710b5e42982d707463662403cbd509ca1e1c3c186e70ea645344c283b913490c16604830515fd1a063409259110d1a06340903111322254010888d110e1edc058868106d607ac1b88471197220348cd80c7100e133428881fd1ffa2e9a450c3911e69225644382671129227e7a18f2b073a3ce244ac6812062008444a489984da221a44bc11703a522561b8887a910f221c07b488f84ae42a2446c5670d01089e019822717ed222e1d58b5891130c1c17d899690e721cc019488786e21a02442cd2f1dca09247a0465f8d7e197a340c6810bb121fe4fc830313c51a0613686810bb121e660992248d0309a434048759e7622e477047759dbe0e7c6c4468181ee0084241917704c642a216bc8531e55008601088790cba11d418a420fa05e249c1c3895e834b1dd4387402190f221d432e83150d020084130826721521564818847108ce083c5528a29149e2a648f281a4841f1334107887d0dbd083e4f389dd041e0b5a43cc8790bb121f625e84c115b5204e40988630346076c260910690f309b4340487583022f8a340c68101ee060423983148d034294340400793aa26a44d08665000d211e43c89a8800f1ac40034681862a1afc07b807108de0db43f6868108ca1954010866385f20b0c2668663135228a45538a4f13ea2a3c260820f024637aa331c87510f2198c42391a3102521e64c589bd051237f243ac97f0cc6218e14489dc82671994099418993aa25fc4e6897d0311211e1448a3a90270a2452247ff869e17fa3f7c9af133e1abc8b747cd94161ce2257c4af19c60e4467444af87560e4c6a44021804212bc2af8879010a0b042708471099a282c36fc813108d18166f687ef1ec21042257d0df03020086010831485b73e9c2644253896a056425b887513c106e611d8e8e82b312d425b89fa8043159c2ec90dd0d7e159c2ee80710fda1a0401082f908de05620c6c86320561ffa0acc4e1099a16ac01283cf030a05647844185896a12bc54a4159879e0632012ca8b150226944f786af20f9008617c856710fe176432a90dd0ace1afc2ee846f08ca16ac2ec85910b5e1fb4038807b010205640dc8185002a008401291c310ae1f920c2c4e1099a061435e83cf10fa06348a384b5096e2fa44f5418d9f1208c47634185830a1af40f4908505b62de20c2c4b5095e2ada0acc6bf17aa0f3c2ee85ab02b2000c129818482b317742c881590b561a8c2d786bd03d205540c686052292421416dc78705b60a2451842db8dce0b6c8a58994831b1f340c641598d46072c0ac868d004a1b7a441c5670bb12206106803300c24444330487f8d7e0c443f6868090fb0f3c22a487b818e3934680822f1c7921e60f58f3f218521d614484548a8b16b42a940c7818e151411d82391a2121ce6058225175921c6050837e90df198410f486d8ac6146207cd19301f20bdc0648203054a00a2435c425086e053a3bac775174e08ec434c83d1a8a0c6c1c58d369027204c68c82251a0d219e11e8c651e590d6e31783728267061c1ad412f826604bc014408b8b4e16a404585ca90cb453c2be466d8066136a247c329040d06661f1848f0b42066433648639eb240ac6d440a58386029432046e1864a190401481d3022e0bda0c6c029229e06320c7c18f0dc1215600f914e8bdb17b442a8d7290a30d6459846638cc626644288a6090c328bc4ed8a292302261242fc6bf1152005429b865e90bb2a041e78a8e90b70e8c1c4839b1b49216621d813887b30f648a948578932126c2128dc290ab17b47cc4853a4863ce41cf8d9e90a3050c2dc484f8b5a415a36fc6df0052046433c484d9b123b841cf8ede9097363c77883a91e1121260c08482908f348c72a82291d4d21163e98d1e855f0bd415782f69087) (q (ReplayFast.packedGroup 6 0x41b692410b1e04fc07f83810bda0dc445485af089e01541319097038a0b6c0c682e1047a3dd41cb8dbe81ff0054000837106ce0db417c92410b0a01c42d5910b0bee49542ee80870d520104162800780020694207845d000e03fc127828b052628bc50f89db21ea28a2127c24f04a61c7a07fc0ff049e0e6c1d181ad9b5608f46b940ff85160a4c1ee8a28800f48f400392350736362a003ce2d049e0f7400382650b7206b40a180ff141909964fa8aa7226629ca127ce2d02b2001c3f5893c82b31ce40ac41a5899a02dc4b181a50a9a0706505887d097628720d2c963099a07041ee81a4838338b429541a58f9a05664968943063a241205bc4cd038237f4044ca0b10fa281a00ac36d00290156410838d1dfe0e4c6c74015a48209a40008371115249042c8806b00aa197c307801480ab015404480550afa1edc0d2800106e222a4920859100d61b0c92a81550b5246ba044c57d104e17b40ac82e1099a103c6328239071901561b88483000204fc920914f2216021c020801106e216ac92a8367204a072c0d2858f00e201ac8bb90bf103a141c3ba85ab0bba1aa492a9025016e0dd445485910b0a015423d840f104e0a6c0008e2d02b2099412783dd011231941238e86849f209c1278289067509967168827210a413c3c486d7049e0f74075424f904e38b484287850f3a1fbc0eac30d12810156413845d00aa1d9c5f78a0b038208e41238e8e8383184c6fb8ef51d9239520d2d2410b5a06941318282834b0dc4920858f06ce17dc2d785910c4e069484b81cb0b1e16b4068800100d615f43db821721f61b8a0d2c263248104fe007901a826704cc1ce91c482673cdc1c38f3c81f31d5444f406f838229341818a9280c73bd46d480e11eb1008677d8ed71c9e18446f84001800207bc230846b101a018c92a85d90b56154401091f501ed008603185d904da0004031925522d617643d285a708ea11cc28b88db00de00843db857c80df0004031925504ca07bc2d49033010222a440680f880c700040f7880d08d611d4239826522d6157c2b1924d06e240cc07d80f72222466c0648bfb21ba1d24096806f0b4e470c24d8021222648648cb806280df00043a487370b4e1a7c17b406384ce0b4201bc05f0dc1000634080010c5a01bc01b80630fda04cc07b919b05ee11bc31791f4826700dc031826d0d02000431686bf00de17748c9884f05ed018e2ec80378ace000600081eb0d02053401b806f04da09842ec873721520bdc44090bc800300dc1368001027e00dc0538261215217642af86810e6e01bc182919b05ee42f488582f305f20b0c162845303aa099c1b581a5081e11740318132834b133442381a507723c34778824d874e3c220d2caa7154a1aac1d841998f2e1c5c2f74001800204fc01b80a704c242a42ec855f0d021cdc037830523360bdc85e910b05e60be488881ff05860b1400c845303aa18bc821826701620dac0cc847b081e04ce340873700de0c148cd82f703fe0bcc2ec855f217a442c22981d5041a0be42ac9111208600dc05880a705a606948e185db0d5204cc19583b90e6234ec385824f049a00bc63282071df637c41948ed683330c9422e8cc5099a211c0cc84db07420e6c1dc8ef889b72a9c25d8a8e833313340d291c303321aa41d883b91dea0e7478c43b194e62a9c55289f5151e19940c381230c0e420209fc03704c242a42ec855f0d021cdc037830523360bdc85e910b05e60be488881ff08a607548218267014e15641b5813f17aa136c22e807909ca1e0c3a984e907621f7c82c81a489d3289c3048a2c89b71334505849f9e12353411d8e84827f01e439c83b1027d114e03786810e6e386a1d8d1e50d5e2ab21d7c2f3230a1902182c03705eb09b4920413f879e1f7a01bc0f7006e04fc2c8858f0d0201bc17a81ff0302417a17ac181103504fe01b8681234a01bc8b4818121a900de8d2803704d2176203cc253096e12d41e78a02806f4694037868100f217645929193115216bc17982f7217e214401b413d805219ac3124089875e414c2744037864a42fc26d86a900e20db401b82db09320b840c591490ffa0a24401849e806f0be42c28375229e1a6c04482c3058a38b417a840f08ba018c3f88ed3006e1274129884b02660cac431873509821d5c41141339c5a04cc4d440379c5a0c145ea84e5100e1e143a8879d075e0ec43f7833108a600dc09e813f0d8e2d323f8c7f107460e6c6b98dab047a362a3f8ce2d0fe20c16003813306560c1439781430f3a2bbc8b78a7e82672a645148aa514e62a144fa8aa70c3e050c19181328fe30f3c39c8a6f15160c744f742f5899a0bd4425854d141621f443189f48a9b3a1411e8f8885eb133471682f51bfa0094295c8470a56218c1dc82890746190c521452b94e627d4553835d897a048c83b4025879e1f3401242f590ba0cac397879d0f9a2b6c503920314f50b860c68f731b7a0e4c7ac418d90b6063203cd1a52152098c2ec406f80de14ac441406f8d0201bc10182a500f109f620a87f11ec506760ce88b1107e08bc41e419d9a8a3fec1178834822f045c6ca90a11b1d045e08b8ef107563c3208bc3a5073e3be2037c06f16621a042d5852b0bb21cdc08b819d0c5e223c036854d115e0d720cec2f50376067208bc2df05c21fd2037c35d04ce080c295835d0166) (ReplayFast.packedGroup 6 0xd9c03d86510a8e0c4c4388113023214ec13082c1058a15040bd853f0a9a00dc34e88408a9b155485f9057203a0f8a29fc6c508d613b413e89b282f705ec85785550e6514ee13680068227044c44b45178cee40ba285c41100f6142c288c007016203bc01f826104da099c90d87b700f21a7431a8fb9217e120a285c315064a104400380b101de03c403d803f058a09b428581490ca2151c387900906ce0c4a285c5110e1e0e0c16a862289d30d3c1f14411800e00fc290808684fb1814208842104f9123e14a921489031f2c3ea83990756384a229cab10a1a1d9a203c28517450ee61858382876f0edc6c586f51de90ede1db83a7075236521dbcf19072f0eac6c843858af615fc24084ce86bb39bc29d8d76804b2fe401285b8861715ec3d642f78eb60e1216ac2d51bf90aa615482f685ab121473c428d890a101a143cda7072e3d32107cef11ca63c3c7648df2837b228c732409b878e0f1489f81bd0396026a003c36d000d05ee0bd8286804b2fe44b6841f1f39001e1078007004a368c1b882470bc1083e0038116816f0c943fc400784d2001c1b380819b6e083c1374055a27e1dfa003c28d00aa001c1008367004a2c94040857711b6145c585852b016e14fc28585cb0d9a11bc232814b099a43f48a78497003e370a05bc0071616411c05b420f8d023efa05bc055000e0a34040857711b6145c05b84f3104e0f6c09ec24704723a1a05bc28d010215dc46d8517004a1dd2040c28d00aa001c100837100f602040128007161602dc81c820e816f2c2c131813d08a6100c03c8377043d01561468007004a01542bb88db01022c9428b82d506e211bc2bb91e3099a02dc366822323b6125c2c042d5851a001c01280550aee236c28b884d09e6209c1ed8d8f1de248d435491d31e110a3609f8007051a0d9c3d8913f229e17b4012813f06ce001c3d8913f229e08e42be428d851a01542bb8025000e2c2c2c990bf0a5e120a146c13f00aa453c0d6c367227d06966328e58804b0b041b3848f004a069418882f90cba11bc2398585000e2c2c1319039041e0a3484a921320f506961608025058619542378473016d0326534913e804b0b04012405f8c2a0a5430840359ce22a1c0d283cf146900961b3848f0586001c01a805f06e200948ef8517019203348a78b0b217e237a012c585000e00d402f919306e20d9c18a82d305f201c416282ad004a052c89f869d20ae1fd2012c025081e11740d68f8305aa39bc11e8f5a85ab319472e8e870c56376a0d6c0c5150e0a54564910906162bac1e78aba804b1334012854d14160ee426d8295143100960128a870cc60a541ae405f806a0d9c00387b1227e017c0acc77f02c5017e01a8367000e1ec489f813f229e17b42c2831500be25c409d84e906e20b4c17c82c5055a14ac0ac846108d6051c6e181ad10320b54602870301fa17bc7138ec91f0d05662f68557081e31940ac823d076d155e2f68147099a0b840c6823d0e323d6a247c1631b6e1a043bf405f80820ac402f403585820c541698557022e01542bb88db0a2e0b1415682c3016e103c3548d8b1c9e00d424746a998ca35bc1cf8e528aaf001c09f837106ce045c02a914f227e2c2c85f85568d271e4c1f142378d263bdc78f8df9046e3b7229ec2570a7906c615a82cb036118b631680788d3f18d485f451b88f63f6c08d8cc489e7146c2794693846a3a6c74f8de5046e3ab232fc2970cbd1a0689f869a8cef16fc9178e588c2b18544fb405f80be1ec2336c69d0d3217fc33e448f9a763bec7278ed7091e37c202fc4e9027e021c375869d00bd0cde2838336860322245268301134d199e6f28e9f08323a9225fcedf1bde1064771435d954628644e891a315f90a364d98e710b0e12fc39c8861051a0d72331c9e5052a2a5454789f1063a29c20acc159052e0a4c53a8aa313ee0c7455541598f02056432fc2951279155e81785570cbe0e7c6b7465f873e48e22abc5571ded184e33e83ca850f16c414344bf936612fc14682950c26276a25fc35d0c2a0a2425f8a488c83272c2c94625a27619da30ac28913bd184e4d9828d097e28ba308c28d13b516e67b684211ec90d764d589f7155629d40eb835c8b6b425431745579d3e08ac72745518c6e11ea0d6c1ad0eba170c53241ad8aa203843eb87db035915464b9890d236e24fa142d17900c245dc06682848a7b085c28c452b8a1a14f2274c011207513963178557053d126e24d84e51ce60e5c6b944e5871e0e4c6bc449b9aea39b41d48e7c86170c2c838445381921892205c07f0de50ee625b887c876300ec30a4237884608da1c6c4fd0dd90e1e03f85b4844f089c439433b83ba3fb2194c3270d250c1635a905a855f00f48aa4265890a10b427e8383003e13fc2054253841a19b2127c1d70ec105a619181688353106c0d441a5852a46ca07fc6b3213101e68c28666802b37bc76f8e4d1d923baa003d24104da000400386bf0ace1774920859108de163c2d7813f0b56470c1b6801508ca11cc42780710caa189c18882f90cc6133403c82e0800f000400a83711152001c18a813f00d6010c8248149055d001e000836d2482163c09f80ff07020dc40039255109e083a003c00106e20db4920858f027e03fc1c0820f049e00541b882c3058a49040d2836d05f216140388006849f213c35485dc834b))) (q (ReplayFast.packedGroup 6 0xc940038045081e1c642ba87b108660d84213846b05c200fc6f98d211da23bfc7838f0905ce0b8c016805901220cd476c45758a72164c2bc91f7064a0a0c173846b007d02361008c1c807f00fc2c94045811a0c3c0928539069201140068947161608845ff408d824a14e41a48045001a251c585808d094b087c5ff408d824a251c88a85390e32164c2bc82ad0aea14ac58591f705660c541928349008a0044006806b071a102c84a8555038a15cc362836101e2118442b85e5011a25c40a384a50e66181c3a4c75d1409037e69180df1b210236046810d094a106e7888df708363c6a399ce93047a3e72046c7330119048649a8961125604844b4408d9a42394c77e8f091db23bfc6c78f07005e016c04647339e1e3c242098f068e3349a409242e180d614ac8ca82e1040104960928181000e0492308c61107b60f744b9471781a60f2a140c25505010a860358beb05411c2e0c080068deb021400346f38322087a376ce5b1d5a08a4694410d821a25541e98ab48dd712ac57c46e187a2390c354c22f044a3412092c1250cba147204dc69b013517d611d8e72879b17d474b90e51a190a061e682808ceb092411e8d0689c70a5c33a4197832e138a350cd3d18ca341a06ecf091b7a03746a6412584d204945ff4693849208f4681412586b6098c84a8cfd024913b62768692804300841b94681806200ec675412584c60492333ce4f1dee090c68f420f861e086a092c26d01ee0b143338269058604942668680824b0be4107812506e5035e1e383c501ae3ca2092c1251cf211342dac4e517fd04964f287e907c204945ff85b515651a060a380250cef08f41248cda84031eac100466784d22c2c3f1866386b62ffa31ad233246a362c1cd8d8e85532b94154462b9a621442311c5f51a1a092474b4615879a3ee2218ce551e2e090c691409d813a453a154c3870502072c15483cc87a334146328d38840308044a583d1086118464b783df15f9128688486af0d722c02069c0d3094117962028dc310aa35f225ec5e50f35129625d84bd094a285a2e4c55b0b9118367b28dc907263df22a8c5510629039e05680e68c0b0c244c0457f8afe3ff229fc8a715120c3429f45fba03e35041d68ce08bdf21fc18482fb13d112e64a184b9120916e635a863e83db07b4773408b818e09a404585b902f617b623a8471099916e613380c68b0709bc34d8db68a171aac71942f18812185a045c50b05e21afc000806b01161772285c56705e30004035850b0b721edc2c1858f0b221ebc17882b507b1171e1d58d3c8b73142c000806b0f6e160c2af85630ba2174c2c786e310621ebc05b85fb1029160e28587b70e6e0bc415a80c68a23348472982431e15142e2c1884d0a1616e41cf85108b73337c1178d808b0709b46d1826710f516063de8e030f663842052c1cb014915f61ee84548a9b15f42a683a7114115f67978f43071e3cda2bbc1d911f5155e1fa8be08a9b3cac1ca8f248a8f171c05a45419382269c1868a9283ab150418381d48a8323c418488fe8a7f229c4d2453b8b5a189212cc0b5013209642c14517831a0a2448b45158472091468245119a5a08bc758450b9dbe34ac1178eae826704cc79792451e4d064600c819089d30e3c78244bfa4b6031a253d0d70675123e67f845198ca347a21dc3cb01ae42f220fce5308233484109c23f1dc1031e109887b018e3042206d029240e3b82203c54f0edd064600b81910cc10ea63d782f086ef4674818435d8a6215a209bc1e123cd04c609b81308603198485e42d785ae214c79342e18cfa0f12143c435099905ee3e7840d02f508061ef8ac2831b06341ee9026831b238c49e417b8c1a3d9c1d28da8823303f40ca41139d1a376201bc18d05c200dc143410d87a20f7c4a240f189da13a4265401d8ae60072077c82b1cb903b6204827c810f3a0c20b8e8a80f72e641ae403f8d8a15ca01bc3a91b6500861e4904a800f0dc41b68411000e0004010820100f6021c328803708e603bc078846f007e0d9c000843b22ae0c9c019814b006a08c4651403f800e123c003865504ce001c00082010ca202c407780f1014e03b41308ba3094e26ca010c36d000e104407780f1006e00fc010846f06ee104400380b1007e01ec01b80210c5a11bc23980ef01e2021c24181fd04d61944266810d0226046421e8b89083e3082089c4bf1e2608d4333410d8602486a010c2c305f21044003803708e601ec043863908de119432a8267016203bc0788001014e2f7c086865101da044c73c802104da31940bd8e5686ef04e421d8033184e0a1611a8c0a82f7145c4f2410d8a2a188c3ec8e78810f00dc003803f00c2021c07780f103fe19440bd8451021905ee003803f00c2021c188810d84c20a1201bc36d006d017634e86a0806f001c208800100f603c4077803702f60ddc20391770f6e14441008651021a042c21d805d04623132203c0ef01e20c9c26f840686ef05ec01b8007082203bc078807b00020c9421d8651040214420bdc2c3006f001c208803702f60ddc8bb848f84ce120a1bbc00704c2101a0bdc037000e1044285807b000200fc0bd80b100f2080431a8651217e100a0bdc037082201ec003803f016201e41308376806f00dc18a4149891e263414489aa806f104400380ef064a03c4000850b040200fc058814903a6) (q (ReplayFast.packedGroup 6 0x23520efc0850b6a0dca0dec0d50ccd03960728ac8834b4174404418f90ea2d4c78582351d4506267c48d4d04863a120bac175151d0616296901680db07fc036802882eb2a041ea8a9082c3475450c41558a521b3a09ec05f096e39c2050c3f50142077c49e413583ae15da090cf19072e3bd2050c3f5014226a206fc39b1df103766a0823b1ced014e42287d31a060894689402b803a490406e801d01c21cdc1b2855908d611bc238840f05f20b0469d831501be48f48a180530c36187408b923d025a1c3c7fe856b0b4e0964015811d1c9e3bb40fa820706663a5208ec39d0349037600e80e10e6e158c2af836508d611bc238845d05820c5406e80dfa216409406c81cb217a1fd206ec2ad062a0b4c2ac840f05f20b0c06e817b0a422fac06f853b005604740c6914300a60a4c30f890911ee467c4ad40dd858601ac18a82d30e6e04b420782f9093a19ec06e851902b20964015811d031a450c02982930e7247a208ed01107a208ec6ed8e8b1cde1f4472e40dfa17a037c37040e1803a176206ac6931a7d03466a08d370732338205bc18509b502860f387e6813b425c3fb828280c705d40034053831a155c8a1403f8e5225da012c41f0a2a221a00ec03f004a098c035805306ca1474325865708e60072029c37106d614bc2c7855f0ba6174404584070be60bac84b81cb103900fe01f805308f2001a02cc059027a06f202ccf0b1ca60904770403f80a6001c01f802504da09a4238847508ce0db40bb8b3f099a0b44204827d028e18d2029c02504d20f62028c28b145900fe01f8269004a014415c858f0b2201ac40d805307b211c45aa90390905014e307857880a30094131803f00a20adc09a8c9102ee0e041b94051807e00942c7826d04d2161416885af07b2020c23a806b08e2119c1b684cd0812028413e82e3058e018c6328e85073e35e201fc02504d2102a012c053058a01ac012855f0dc617442e9805104c609a40bc8475061e101c23884cd06d60dc426c86df0b4209f40444025858a00fc16280510b1e1644136826304d2161423c85af08ea0be423884670302133418780250b5a425c84a80d1038a126417180d7086203843f48059024100960bc8181099a0c3c01282b3001a083c5ff406780ce12dc260896e80a30144029c2c5007d0146028856700a611bc13480070a72163c2d786270d7e17742d48349001a1292033c90b096a2442028c05306d6019c03580530a72163c18a87af055a01441a4800d013a1b0c92a81f30b5a3ca204ec051058a019c18a858f00a60be4136826304d216142d7800706c211ec0e08cc501ae10c41f287e91a621ccc0c7809d212e42540e2818d2286190c2d680d109321f940c4409d82c2181c4918289128501462358053062a019c16182ad058a001c1348bff05ca09a45ff85af068e01ac29c858f0f5e09b41b084270cf217fc05086e305c6085c10c805101ae12a2033c05300d614e4134806706921334006815524aa141c2d6821f000e2ffa033c43300a70494003826d04c609a403582c3055a014c15480670b5a425c84a8615038a072c04e811d016e159c23984cd03820a3a05bc263024a3f5484b80d50aaa0c5410b86e30bf21004227847a80cf0aa416282c3024a001c136826900ce159c23984cd0049019e15482c5055a0b0c092858f0b22001c136826900d60c5419287af00ce02dc1ad85d30ba2168413e89630c690d6e00380250d860d6c0f940b784da09a403586e302aa157c012c0b7004a19dc6fe40b78112258c218406780d616442c787af064a133426586c302aa141c33487dd08fe17fc05b8373090e20e43e2806682ab1b0c2c886e30abe0552154c26d000e09a41618053024a1644131806b08de0c541fb82a9212e14ec10b82e5038a1b8c1fd880487ef0b14161800704d20c5419285b3088611ac0f885510a0e0fdc17186f30dbd16ce03581250b22163c18a87af058a0ab42a8850708d603722a8c12500d61b8c2af800704d2198a28bc371011512a624f851708610b8e1719149143a12a450a40df81be145a24dc37d12350e0644e808a8143125c3a584930142442c1c042c7925e254c49c82c712b107060e0808885c30b844a983d315650b861e783dd12890a3e667849b047a1832070c967128225d4499872b129d037e806828f0319037626488110ffd035e06e80e101bd024611e824919d50076297801d05c20c9c3d88c1c80a3014438b809101ad05864a0893312ea2484487866502c107ce18a81f30aa1164e924922a8943451c4bf42a18a420a82171c4b705c50e36188862c863f1384250420380fe0e32087c203021d059618f81648047134c01142ff86660bfa2bcc85f0bb10bae10182ea80370c3400d40e181c6038467340a5814a0bca2bac3dd23e115ce2838631233914ae7668337070d102e00383d887f305dc00343c58c0e25c21c1c3d91d9a031a1acc1e721c10cd635985c486070c24181892485c71304375418f921e181c488405186b216cc1e2403f807e1c2c18881250a72063c32d864f056601442c9857300662c9c1148ba8831f00fc188806b024a14e40c787b0856707441a4418f8b262c2c295838d24ba102a06bc01f023a0fe41c14091838a063c1e3403f824a0dac01f40598c0e1cca022c3c90c5e035a01fc03f08e2011201fc1250a72164c2bc82b3062a) (ReplayFast.packedGroup 6 0x191c30d861d0b1a162427c438f810a000454892531502166c4d3855b046205d454781e300c632f2038c41b071e37d42098070871f106c20a84211e290e161c2839f07563b2a1c2cd87073a360a019c03310b105ae019816a86ef00cc2a34339806613b20c8c033032103c601980f0864f00cc1dc432180660e12185c03306150c06019878e82fb00cc0be42bb80661fea159c0330cc10a8e01985cc853300cc2cf428f8066203a146c0330a950a1601983e283a700cc0e942818b6242ba13cc0330bd105b6019816d23f508de007823684571e1437787830e4208ac8514237803e0a0211ac267004908c60f780cc845b00747ee4169828605a2115d0c521e108467c88cf6830308440038181109108962ec8200830308441b682cd044a08ac15a8180831f255c56e83e115b106060c08211000e056c11b8eeb1dbe37bc14e8ed483030844003818104220db40c788bd04d208d413c822d1d7608c41d58d8484f3063c45e826904622f7211acf47045a3b3a118c2671179063e1088007030208440038a5b04d208c41238eb506da3abc1ce818e84570fe410842258e160846115822517fe08d41238210846b08945ff8d1b045a0842115c22517fe0914108422597fe0894108824b04663aa2112cbff1a1e349411a8211858221e20fdc4250ecd07e61478f77071e3e2a0efc5ab227e10ea0e7c085000202343db41bf867242ba0dbc2991679018e54a858d152100fe19291d7007d00ce01981cf037e0c9c03182eb170e1ec2019c1b718160b045d4803300c608ac61341b7836e309c031c36b00c506de11a803280c700cc03181df050a077c21e82c1036e07e45ac41b7814e06da0efc063046200ca031c06303be2f7c0538745003a10f419392010565077e0ef826703f60b045ad41fb845a00ca0efc06303f6077c5ac41fb887a07e61cf8c1c80c707ec031821116b2089461581f9087a0e4c3898c14844b10f40fd821100c6222a108c0630e8a0c9c3d88033041a0b0c28b41fb8066309c5ba8225179506de0318bde82bb2f1418041558a9e0dda0a0c1ff0c9216b42b9854481a7034c1e3404380860842060c44d0181015e21183310bce00b408281fb07620a741c08ea102aa057439d86ab01fa015c0ca82a3030e1262047c5230bce00b40aa83811d4219c4337873b011e1cf2060c425051a007c15d408f87620a740eb80fd0546061c0ca85e7020a07ec211803b0662030418c856f0f22015c24c85430775015e02b808f0d8d03063108321028204140fd803b06621c9439387230e3a1ed40db868b0ef2330c06085430b7615b413c85a489331bec3dd8cc288a728bc145894282ab055405740398072376c0168d0484f7167413d41518d660542013c311004d0f162838c03044109960a383c50e910046132842d0692003c00884528557149c155876a89070b4c0ca4395872a0814241838b06da18aa1cac48307160e547c4849909060e441c58f5a8933120c1c5825b1d0d120e7ba89bb07423df4219836d128e351c73f823b1e0511fe000864088af0334819428f873a0a3a221c06309bd107e3618fc8826b077409a43cf86821c3a1acc1e909c238b4042835881e303c426640a5a30a0292011c6af004505860b083db079e2802192c1d703b2076c478428385de007201cc02f007233ca050c1e71f6a0282038ce2b050638e4038839d1c3d0a0e71580711c3e0e7c1368d6a80e30dac038836d19f501c671b80711ad6090c1338de280e30c9471c80a700e20a0a203c36b01c10da61b880e180020382192c3a51c550bce21b806321a6011c0b58222844f072c17987f683ef0e9c274408d9d9a133c1d44063814e023403182cb03ed018e10284d900c6089a046c325010a11d40464325864a02340e781bf05d5023620f83270f621a8c869926b01190c9634a81bf064a0db4278874f08e60da486983150f6e101c5d6441f8d461a542ee81f980660834192837106d607e4045440780660c9404282290f6e2caa066c0cd05d510062048f0687f7209c1ed84f287ef14a430543f587ea0c1c1868a7687eb268c184899e87ab12ec34143d189821a0a153c2a70ae5098e34b868f04a6098a1cbc65f12d506368a18309031905ce205854f018d05ae042817302d6151a1c0c4230c990bf60fe820b0412095417e853c82db05b409f435f8dea00721adc0d3216d0cce3228bec814303a42d180a08057000401541f383e63ffa194c1b322710c3e6a9842319e50bbe042800701ed0bae042800701f50b9e0428001018a0c1c54342c7905e2cf2159ca5516f62d8a0c5c18b14f218d2154cf5d1e9a0e547ac428f874e2292141c0f7003909f6000801c84c70b9c10e42599ade33741218d928483350c77c421983de432210bc42d0691083e2e18f9a83eb032c067884311b507ce3548d1683d70bbc34f90d4813f071404f926081e718dc8b0835e810b02143d380f283bf099c5ef41259aaa39ba068c4af01a103ce092808508e203cc1b5894707b103ce092846708f202140f5800101e602c4059826704c220340ef848b0da103ce092808503d600040798457101504960b88085024a4444194847103d607cc43790a509f602cc1a441f388e20494042894706d62ffa092c5ed02e207ac042911103a6203c1948001024a119c23c8475214a099c13081df099e236c0c58035027a)))) (q (q (ReplayFast.packedGroup 6 0xad43364071806a0a0a025c5d90b5e124c24b81c5204a1df2011c03500460a0c2ec402388d60b8c219803506c20db422e846f08e203dc06b91210402184400e913f041e243447e813512ca25744b5891f0286187c191877b04ea008a01ac36d04ce00d41b583d8806b01c401a81ef00960dac888865905d60b0c0c081ff08ae0aec33584fb244e030201ac0350866133201ac03500e20b041b58361068244440518427038210c433a81b90d4d028e24b84950d3202640a580a2806b01c41b0836b0582053c263831320120b8c000818901a610c429c847f0069053e025807103de466c88882eb08d611847d281c90a06201433540d3886219d410840c185be053a038c171009601c4238846b064d01c61b591150bb23e9427f804b02e20b94160806b01820d842158beb06ee034c0bf82c303e211cc2308dc3071601c408685108717099431142e586ee13bc8f7417186d605c47d284fb17ce06020b8c17103960b04025836b06c211ac22e842b016a09b41e3868d044a0b940f9409f8d36027c24a4303874a3642135c30304d5036e06d89b707a623f204dd13f013509ae4a082fb1251096e703826b1c060dac135825b1c0509ae135839d1c1d09ae1cf826d1ac1096e12d836d19dd096e12d8e0f1c0e0e841d28e0b1ac210cc1c5425b9c1a381c1218dd704b6382c1d1826b1ac10e2e7d28533128e381c1c58e05085637bc37a8b0884230e546ad4091812208421c7c4231ded0e3635e86af11190d8e21a802a86b73be43448eee86030e4c38f417782ee40f2019c30100650d3e056897686973c2c1a4c24b1a410ca67558d2704523962193c1f106ed0bb610a838c850b0a141a7832685530e9c1ce8e84805f00bc8e441f983f20aa20e9c2ed03a50afe14b83e10d6a01d41868329228901461498050845f08ec1178dd284a7094c10f42b381760282155c00100d61922001c271000616c2131c4e50301015e1318180800b001402b408f800a023a147c00522e9093600286fc8463001437b4217800a1b4a0fdc0050f29037e0fd8f0d01be3c620fdc1fb1de20e8477a41fb873a0932087c10f075d05561598220822316b42b98553011502fe1138fb902a9001605f8365000a0faa05fc0bf08260f8c25140bf8a2600141b383ea8023486404290d2800b02fc00281fb00221574220811109fa14dc2348391088e0e9c0958508822302fc2ae81110dea07ec00e840508d104460088005088210a405f834b23320dca060c4390221001600280bf802210e41f340058aba001420c80bf042e030205fc57100220afc2804005800a1cec36480be800b134c26a821707de0fb400284f50685085e3b286cb017f02fc1c783710a1d07ee1dd8476818317ac08483f280230eec217847706920044060844103f615742118571022b011c08a41fb885e0eec23b834900220304220840f1f4a48a420a411582d64862060c41707721572008c349077611dc21780c10aba00442208c710ed61c2408a843f0ae2099c3c684a2822b31c43b286cb1f4a251c29984a30a1e02fc1f583630eb100461a483bb08ee03042ae804b09ae134c26a84d1002210b410b8503022a2acc56a8acd07fe0d6a08ac0c10aba0d241dd8477085a135c26a811508c22aba08ac42d1fb211840e48dc30462121c08a81ef051d03061a4842f076211a41dd84770826128c155844101820e44223812b0a1a2fac0fd40c18722111c242900901820c4a155c03d055631c2209c3bb04ce11da202c391088e0a8637a82a086930ec4234850906920e9c2ae43498a12101421783bb08ee012c20989470692105625185330a1e0db43ac441386d60db428784d309aa144c2138361088212f41f54405885e103c20e855d07cf251c25183e706da144a1f3c36b07c7090c28743bb876211a41d5855d075a14241dcc36b06da096c28785130486128a1d8c26d05050e3e1c7851287270a4c1458a28871f135c26a8c30867b1d1c600423197d6370a115c5310ca615a20f4c085000229440428001060e0bec4cd41e386d6368a0f0cd331a5a0e9466f41c9839210120a3c6c30bad02264d9814704e2022209bc963026e07844c48307144904de512813708e6018c48c857d1475078623c8137826e28920e6c36506d6077c28b4137826e28fc031891903ca1adc0f08a3b08ea26244b1832f00ea1cc437386e5039907860f0813717a9078603183dd123104de51f83091449018e04481e1147e02240318001136602144c48307147a04dc39887b50d76156c87c8a3908c228ec1ed86f083c3018c0008089136602144c48307147a04dc39a878b0d7607842398a3b09d602242398a3b00020f6c51e41cd88c228e2044c063010a08c40f18001011226fc18389e4811302240318085052a073419e8978839b018c18381cc83c702140f4800115ae26f418381e283d307a40f089bc83c7022435d91cf0e6a1cbc3c5879d077e2b6c8fe8a7a8327161411541758d5a4562031c175152611cc5478a2513e2018c84a825114e2482454a406395020004548859b152a1bd404289a7151e078c05b806307ce21dc26686750492091c1608d2e82eb289431c80850dea0e3c546854102ea19645474175810a269c0008a910d66156c0c9834b09c244fc0008a910ab62a042cd86b31126224404289a702ea2a3c0f18cbd19a60ccc29187870f6a) (q (ReplayFast.packedGroup 6 0x45c133836b06ca02941d88009022e44fc1b88521217a0622052c36b014a062c06f40a580120dac1b880a502d603dc386857f237e3ff413c8056814b0074004836b0e1a045c7fe81c72012143407a820108d6029416a810c81eb00241b5870d0eee045c8df82791ffa143427e90090132071c39b85db0672063490d836305c203d416a417380120214035847108ea0dac0b9801d0e1a05dc2af856302ea066428c417782ee0dac0428173003a045c004870d038e0d9489f837102f205fc0be83cb038a064a0ccc3790989064e0ae82c10313014c1ce832882fb15ec1e085cf054505e61b2913f010a01ac1b888170c260f2c29a80c70a423ca20bbc479066d05d6042801d09fe141c03584710b561cdc0784173803a037a0b6c7370ace0d940e685f7204a01f40e587f5062901f631781de808705b474c804301ae0dc40c0404386e2010c7a48fa1048e3c82021c07d02da3a6437a804282db05b43858f4882db08e4790411d8012047403fcef303323b5a02bc6f5016205cc0b682610a1a13f403f800102ea1b1418584cf00ad05d613384fd00021bd41c1416d898605b20b9c6f5099a07bc07d84610dea00040fa88db099e0dca0b6c21906fd05ae37a90dc82c7194c5aa822a81cf1b5c073415f95d2039a020c1d9015a01020adc1a12175053e78f838f1bf1053601a8372827f1dcc36c84490366069c07441378982321a09ad20d049208f468541318bf6339c2e38d58825f10dc0bb407f80fe0a0201ec6f502d900be01e802e825314d4766411580c604da069c3090cfd01a61608068814705340f5409d845e401204ac5ad0139024e38d849a80e3011c0b540678d860004116404f86ae013633e814a808316340ba40378dea47ec09f8093012a05f2009c32d2162019a007c17b232a00da006c2cf058601340208b09001a031c85e81150026003c098812f009e011c07b801d014609bc12b80710ace041c06990fa80e305cc584813b025215942398070825325c4132830d1cd608ec69a412789221f0a08ac4bf1611041e2af886c820b16b42d485ab10ce470a081c39d1a59040685e8f290ba902be29a828d0ad10296329875e80e3133403887c280ef1a1419a405d83260cea02dc3a71a4d00ee3178553079500b602e80a48013041c004802d06d63bc401d8f09083a3c3c32980768077016c08381150506016c165805b005a0dac01d8d21020e394c08b921902f2084a02dc02d06d63bc4004840f020e37cc2118bd71e1d00b6785803b0059002602d80091be60b2c0ad405b80120b0c6f9400980763484004815f1dc20b0401d8d210012057c770805b0cba041c1b58ef103e601dc787816300763484786808f055a3b6203bc4290be21d7a02dc03b1a4200240af8ee11e160b041218e52805b04d4288400980763484016814f0dba002409481051db20ab40124009829e1b7401d8d21005a002415e8129020a3b62004c03b1a4200b47878189015e1d0c36a873b0d9204d478585350e8207f41b28efd00b601dc16081071e1e3bc414e8ed90bfa00ec69083651dfa016c2948331029e1b743cc802d07ca306c77082dd0466049c004810302023a8c0ec854f0a3215ac0d483f720321bfc35586390c763b340e681b106a202f4056824c83630f942228449069a1024235876d08e21e0c27589b48353016c27b85e306aa0d4c22480bd0ee208c20c4c03b05820dac1a58ee0829f062439f803b1a42394c0d48243029d06a61578ef083131cfc01d8d21005a0b3478780af05823b84125814e815f02bc778417186d618aa0b1c27d2029055e31a810b84da037a083c1631be6055c085803b020e18aa0b1c2c302ae056e729803b0821055e3a6810b02ae041e1b5810682af00ec09a8f0a82a70b14012410b8076054c1648df3058218ac1b5810a82a700ec1668024829f0dac785403b8e160db477083f91be63bc41b88f0b00763b640a78f0f0c7a2e3a0a7c371059a016201dc37100b200ec15e8f0e80773bc41fc8df306e23c2c28f803b1dc218f4003815b035211c4233840082830a0c08b413585820d24770410b858a041e7788f0708320dc47878107058248f2083cef11e0e10640838d2105ba3b8206bc6f5209103061ac816713e901a610a82fc804f009c0a984030ca22f6200cc01924b500a6034802924b5023647a89bf134e273c4d84029811a177c01480c081a701a42a78001217a08840ab847b0d8608b2060c2e905a2099c13481e2811b01a492d808d0a62194c17485df02823b32046c08d0a9e01a40e58fb9043d0236130808c8053072c03490bd0052425c12a8069217a177c0148365039606ec84b844306d617dc4328da2805300a4023808d86d6177c019c2831b4500a62ef80690182042c1b5854f04420ba485e81cb0376070c0ff802901a60234237803281a714bc29a825504de026411184370a9903062a787a88147007413f400380063ee204fca9106122b7204dc03d0d0101c632b864b0509019e35b86b11601008e011836b0bb209f4011c361009611ac01a84270866008c1b6846f08e244840388067061a1284260861080cf080489f801d0402019c171809f02c61032038c01d06063c62025c03506da03da011c36b0866109c1b08023009611ac0388427087200d41b0836d068e0d1407b806b0402026c13780a307961c5c0e581b08147) (ReplayFast.packedGroup 6 0x134264847d099a103c24e86f522220b0c156831505a60b041d8886b084a194410a8039091e02fc72c8e5b1baa392c047807e8073018417780a7009a009c17c80011ce2017c18f87390186061c01c409b8762004437a809b068631941ce873b1d32378408c8e60814b000403084cf0dea0bbc8cd9111004e021418a804d0fea1a5c34e836505b6052c7fe4061804e197401382ef062206047d6806080f701340e040578c0e093a027c6f506e5013617784730dea05cc0f783b1000201341b584cf2222086432c80a502ba3ff40ce404d8dea0bbc0a68027010a11cc18a82ad03de118407d81cb019e032c82580f2808b3b7c727823f1a3d009e022802705de05ac084803501f204cc2668ffd08de015a022c6f501ee009c0b581090dea01141ab814d08ba0dac0264045806a1bd4022814d0dea0f6412f8262808b04240008027008a1b140428e2d02d6004407c8133093a133403d828d015e0d74027831f07b642141b284370f0644fc16880150e421ce414d805f00720c5c555404f80020114084816b01f204cc362807b051a486c7388261053e44fa026c4cd01f10116022836b02d604243df80f8808b11bc08486f50382133444240278dea050c027816302b618040668027009a01141de862f1fd2025c05982ec82b704240ad404d809a2fd40a5416382120b9c008404f82120044173815b0c0203342b285610dea009c022904d009e139402640cd854e43ec0dd80cc82b70044042859307b607a20a1c1090022021400083fa821305cc08481ef0dea4444066862f02ba1bd40a141098dea031a06bd1ed145501f60ed870502b60e6487640618dea053201cc011000229cc1ed8a74804b296420b84231c4d00761d8801d0072018401280e100fa018601c806101ae04241d3801d05ea127a06bc00901c20ec411d83711aa101860848039003a0ec41548e88807303840b1800900c208ec1a080d706d200e41d8800119e6071c43440d780c201f40704061803a0ec40bf834100c2035c2c14061807200746ed817f0002071c1a083b11b6e099c092403986d203841d8806100720074744807d80fa058a030c0610073099c070800f007200240ba823b1aa505d601a8ec902f100e61d8811f0072038400780351d1605e40928177090a05d474141778762402420f84c882eb108c00783b1030a11f419e837a80c3038403083ab02c70dac0bc41538846023a08ece851f1a3b24714407d81c20d041b483b11fde01f4114838480fb0ec400e80d700fa047206bc0d7003b007407040d781c20dac070836502ed0076160836b0a6a157c06b8371011640c415382ab003904ae41d817481af157c2d6837105820dac045801d8762097415a801c80c3035c6728061031235da06bc3711b7e01846bb823d0011018600480611b7e091c1248d9d0e163392030c2c10a6a0b2c095854f02a6035c85f806105220f1440b80690005054e6ce8ce5048a0022095cd8302560dc4672412b84663672088c3b10bb503be0568162810f19941e1407b89121322018c39d1d0201ec0e38de0804b35dc74483ad1d09004637a82ef002200941338d04804b0bbc004801101621bd40b58001040a021c0bf80251a620c6c0188110810f1bd400882ef1a96021c0778109806a05e2077cd53082e3192043c2050dea054a018c3211561004617786f5046a0044000804b02f20bbc37a816b001208ec1608d311bb604947448321001e0aa47f98e8b025611f41c08e830e761d8c1bd4011809605e401882ef01621bd40b58193001208ec1338179000234c40928e890642003c29282a91fe6004423e82b11d06021c0778e5d02120fc41a1419385de1bd411a405b9a46016c68f418b826a356a0c4c23b001105fe0bc805906da0b04004836b02e305c412282471a9d05c669682491e7501660bc817102f20dbc385805882fb13340bd417982f20b040be80091a720914793417d9e4e002412383711eb505e6737800902f208e479341798e1634e4004823b1cdd05de89f83b1023905ce37a826701ed058e1e9910280bb077402e402f805e081a09bc28b120904363d88008817f319403f409f817a0f5c050401d8e6e02fa007c00f013e0a1a007c09f021a0dac3298531026e00740078163099e05ca0b1c10d026e0d9489f8162826f0dac1d8817b021a14842af837106d61cdc09b81770572098484b82c5044d05de1308fd4826f157c10f813682e708047fe81f882c71ec407a409f858a027a09bc2c5011504467d48d50821b05ac000836b0ca604341628001091614c407c82b9039d027e1b8836b0ca614c423581630c322fbc36181110531018e548809f02ee018a04fc09f00c7018c4aa8a0903b22b7c0b9813680c7018c548808502ef0c1c4df406380c62a420a1c14d01ed018e04289bf02ee2b3c0a18a0903ae018c4f2847315ba1adc30f832306562b7c53e872d0cca061c1478721063209dc10b4177941211844eb405d80ba0c7209bc0ad026d05ce0c38a7c813f11e404f406582e63ff41db403b8436019401d41758c0a25da0b9c48d03ee0d6a0adc15b1679055e1848ad8823b1dfc13740f5814a0dac0ab83b1022e0d9407a831302ea11bc207817306e208640a580090e1a12140b6854907f6486c0e882d308fa0ab408e4175814a0dac0ab837101ea0864266410d886a058a07ac36b0762))) (q (q (ReplayFast.packedGroup 6 0x44a014c01f02fe0ec40178047052601444ed81e9143e1aac25381f10bb211842ac847501263f3c0144047805e05fc00f810901f203ec0a580bf0612068c39a872f0f161e740438115008e116c19d81f0808f03e40d187350f161cb40ed801f017e1adc1d880c30c3e0a3c2ca833b01ee051c2ac8be0805f007c144828b03d204dc09e804f0d5619940c3802f0342187c02387830f82021c0c2805302ce07c40dd84e680a70a2c144817f0762107c072846d0512078c0b48028805f0a2409b828b027a061c0f48665003e013c029802900ae061401781e3003e013c355813d03760b6402e878705820ad419f8fdb014d015e355805680a70a2400f828b009e07a409e813708be061404387c90f160c1423181f0808f1994191872103f609cc878402f88b607c200fc01902fe007c160801f0586007c32e802f06221c2c02380d50032024421181d10111011e32e8655079900be1b58361003e11cc16083b10e1644fc0f58d30803f00bc00f8479059a102a00fc479005e172c03f8053041242541058047003e016436080191f5a04ec00381d7002205c402d8a6702c101fe12e805280b744fc543817080b3172c36687f304ae069a00fc2ed003e1892029c02f0815011e0c0802f805e099c1d8847308de0dac0be402f805e0adc01782b9005e0dac239801908de119426680ed011100960128178805f00bc00782d0805f00bc038802f02e600342378138805f0ec41b58371018e09bc12a800d05da11e4017403d807a018414a80ca807b0a4c14b8a9a805f496c13f8b6f005e11ac0ae402fa4b6153c0aa819104f210dc093402980d60a2c4c240198762220a00bc0e106d60dc4045855f08ce00f40178221002e0ec410e8019005211741b2802b0e6e025422c804707fa095c083404785ee04ca017c36b08c211740078365076200bc232802b003a07342c0851b026500f62308465005600e60c6801c805703841b48407007a022c01c800f005500f6070836503bd00e61b48407011600e41d88475000a05f201cc3b102da0382018c82707ba06e2017c2c306d600bc1b8836b0116157c02380310d1e1a440bb821f0442025c087403186e20dac0458fdd02ee42f2017c17b025e36dc01781050b560564045402f82f610dc2ed86c30999009e0f2807e8023073c0d489fc800b00d40138011007a099c13083b1000a05fc84a865d099e14ac7fe8869047604944e38e810e290016133802700220014007803d02ee0ec439b855f0ac600ac07886910b5616b48df81010339009e008803d04ce0ec40c58035037a0e74698401184ce004401382c51cb5009e16182670022375401e8cff0762396401380391c9e108c04782ad1c95009e1d88e5901323942008c03502ee099c161803d058a004467683b10482207c121814f005e1c0c07e8027013a014c21186ec804f0ab492d82d300120e746f88efb1d92065476b401182ee00f41d8881f08a208a4017870301fa18a463281bd1be23bec3b4925b09063b5a002c03d04ce09840bb83b1006a0ab416282c30022001401383a1074e0162013c3b1007a00d400280270bea34f2013c39d02390016013800519f208ec6f040279d3208ec6af4005806a00147488ec91ecd001601a80dd026a0e6c6a8823b1cc20014724401180b600447908ef91bf63b2472c40119bfa009c0088df7074e37c2013cefb074e3c6a008c011074e1f4c0de8ed724b60b4c0134001800200c2086c0010219027e000809e826f000409b4039800206d2016c0390059041e01c810681830004060408d80020232097c001025d07c6000830083df000415941eb8002089206dc00101b5063e000818e807f000401f418d800206320f4c00108a5078e000832483bb000413241d780021d220eac00105e5028600080a0839f00041cb41cd80020b820e4c0390751024e0008092838f00042ba41c580721c5a0e1c0010c2106fe000826a8377000425c40f1807203c20dcc00103a906c600082008353000432f41a780721e8a0d0c00106f9066600081c68327000486941678002059a0c4c00112e1061600089628277000409d417f80021ec20bbc0010a4105d600086a482e700045f5416b800244820b1c00120a902d600080b482bb00040f8415b800223d20a6c00111f9052e000891282870004498413d800224b208cc00111dd0426000890281f7000449140f98002245207bc001123903ce00088f281cb000449b40df80022402067c001127103360008950819700044ae40c5800224fa061c001123502fe00089208167000447d40b1800223da057c00111fd029e0008924814b0004482409b80022432042c00111d901fe000890a80f700044b9406d8002247a035c00111e10186000893a80bf000449e404f80022502026c0011285012e00088f88073000403540278bce19cc0ca400185de0ec40588261009e012c01c840f0002037a008cef5011e3b6a000c085004e018416083b1058a061416182ad062a0b4c02680110dea000404d805f074204f41c481bf1ea5017e2fa86a080730214013806105860b14177804f009609840268011000201ec02f8dfd007242545438161018a190c072405f8762000404480de809f0bbc37a9111016202cc013808500c20ab418a804d099a017c0c08035009e21ac036405f814a0184000848b004e021416282ef06d6) (ReplayFast.packedGroup 6 0x3542018c031006f013404a800b003e0ec401e40318032035400c80bf0016007c018401b88f2002a00cc01700fe002c00f83b1007a2a9a005c0170016017c00c81d913e9006600b800b13ea002c00b8053154a0124547889b00be004402b801b1532187c01b83b3008e05442e485970b3200ec3dc87730db200642c580ad027e03a41f481b3008100ee00b800b00a62a940248a8f00362a6430f91e50ab600ea023c61f23ca156c3d087b5007718fc3038aa6806f017c00880731509006e00580170036119c4d4401b8092005c0058a8f154a017c008805700ea048c00d80e70dd1002e024805300ae002c01d855b061a0afc19980cf0c0e0132005c03b00a6012402b855b0016033c01b8acb0f0e1e243da879f009a181c2c680770b7100de258804c8017012400b80b703ce014c14b855b006e012402b83bf09c620043c387850f12162c2c486850b321dc437786d70032011c05580ad015249444f88829105a180c233870113e60514005404780a600dc02480570ab60a5c92886b900b2156c4008599052e13740f3882913e2180c23382ff008e27ca02cc197035e0ed201bc053009226b401b80c3134e156c9288607135d012601d847100a6005c024805f135220dc22e8a98809300ec00b84711c5a014c02b80490ab60c3415f860908ba0182024c03b00a6156c238803700b20124271405988e212dc4bb404988e20122018c1e70061014e043801700fe025402b805321ea01ea02bc01700ae035403f405781aa005c1ef805e802f11cc23a846108d600ec01f80590d6601ac14b800d00ae005c061808903722cca02cc03f00c6010c02d808700a6142c02c406b88e600ec23a83b1003a0124186802301ed012e16282c3055a3a5c6ef81531cbd00de06f809b0b1a020401b804b010a01ac03e90cf0172020c0794081806e012c04284ad01bd00de08c80df010a00dc05c806b167a1cbc3ce83d1013500de06f80810166118404080b3006e130c08c815b01620ec404d858d0d5a0f543e387c10f6a11cc057861f0c0e0a3c31f85bd003900de04284c10136163401b80850136036c2c684c10107026c3568085212a09447d581188103026c1ed80c3241e01aa039c0930db603fa00cc0730031013e00480a680830bfc225403b809e020453b89f900822ab201bc3b11f150026003870b00120d9c1b8808302de11d406581ad019600dc01d8180806f028c2e082a503890026385835f006e0db46d1835f006e0db41b885e1048e002207cc371000103de019921a81e3054c15a8ed481df0144019c023076200ca01ec58d0039005e00b803c81af005c06b4063802e018a009c017002503b600b81c2811b005c04640db802e036a075c017031d039600b812880af005c02b40e1802e075a008c0170021037600b852a81ab005c0e340cb802e06c2062c017066d022600b8088811f005c04740c3802e04ea060c017099d02fe00b85868173005c0a440b5802e05aa052c0171d99026e00b814c8133005c0a14097802e263204ac0170189022e00b809a810f005c4fb4081802e2aa203fc017154501ee00b8a7480f3005c5234071802e01ea036c01700d9019e00b8a4080cb005c57d405d802e29b202dc0171355016600b8a9a80a7005c555402b802e2922011c05300560dac01a802306da0962029c3b100390146011836d07b1008e4a380230011012600b8051135d010e00b84f2801b005c00689f70526026a006c297052a0292000c2cb076200041b5836501010006024800d07620dac00081d5013207e2000c1d500920dac1d8800f00a6000402c823b18ca010c20e8d5880b308ec6a0400186d60ec408f80011ced014e024836b00a60e741b583a1047634f2029c39d074239ca024c36b0282075408540398b7e0022015c3a500110076015801d0067001408b402b803a0b04015836b031500760158d271dd200cc1258f1d06d60072019cee91cb200ac11f8d2680570db477c811705420f3a00ec267022d005e00e80170762101c6db401d8056005c1d88fbf04de0b0420383690116041400e86c3022100767df840700660da40458105003a159c01c401da4aa22a402980870d7e01243db81b9104a04ac0e580ad1f7200a400e4049a4aa11c400b83b10382133409080290306425a019c407002e00ca018c4b702bd006605c80ea802f03841b880050032005a00ec1b9104e0e3402c809f00b602d45114017802e11c400b801d006a00c41d8921a806300d404580e10a9e00a40188261012900c600b8049003b11ac018801c809300d40458029042a16b404b83b1014e007403f804904760172024c04900f10176731839d1cd1005e01a808b00ca017403f80170d86113c0bb825280cb02fc03880350116019c1d881770436087c0f68505099a00ac03240bf830602fa033c0c1002e019c01440c1805216b404b819300521be405fc261212d005e00b847a816b02f405d8a3714661bc44c34099813202d2053c0a71a560ec401a81e0814f040c1d88d32814318cc66986850349011e1f0861f221a06cc023409d814a0f744fa407d895601f2049c1d901dd024600e810c811f007c0c440878762175a021c0431abd01fe1d8873680bb0ec4096405b89c207ba02cc4e10141015e00f81dc80a70ec40f540518b1a26aa023c3e1157a168a013c16706b2009c060402f8812)) (q (ReplayFast.packedGroup 5 0xc8278c0314d5000600c80290002005600580e1001a301c0084005858200540024033858200f402283b1003a00ac211803900c50066019801b076200bc027801d04b60b340178eeb00a203c476f401384e2004a003c019000d00060008006809b060c003402984e200a2001c003000d012e0348006809342540034047870e001a002c0051ce901160028e4e80830014732403d800a375201dc0051c9500d60028cfe805f0014726402b800a396a010c005005e0b42009c0070026483c39681750056019200ac0050582012c68440058762001401a8205000a005401d400580660814002826f04a2008201dc01b05a1005600a836b0012081415683d8804b0c1c1848024802b006c00a40378062031201ac009040a031c1ec85310062029200ac2b9006a00141d88009040a00dc01d8015003a319411f839d061d00de0048036806b0ab401d83b1006900ee0048205008a00de11d8239014d00d60048c0518ca1c1c01a840f0e8208fc16b80370236185a01bc481070206aa01ac40f0262034408d8cf08043002c11c8293052a0082015c71104f5008e004805106e5001e003803507be0242003c037001600d40f2802900560ec401186b1003a11d40038097060e01d41978d1f0e6a0e741d58abe806f002c01b803b060e0c2404b847900f100ee01a803700ce0f74005802908a900de01483b1003a1634005803501da291401b8a4b00760c1c23c89908077066c5224037801600d40f280290ab60c240504035805201b41d8801d0b1a03ea018c01f01e900964d6898113b20b1c4d14021811602640388a5f0129006e00480f905960b0c1ec400180320ec4000847508d6008400d80d9212a44ac2db83c90192095412b817b09de0ce42e781d2804303bc00bc00b002e022200dc01907620004004837319b2080c11b883280330ec4000847306d60d9402a80dd0a6a09ba00bc00d011e03848db80c28003098400b803508e61184235801b000a099c01a847308c211d4235800900320f6400082f105a10066133803500120064000819922361edc0108402803700240078b550fc10066168840919e2009473c80e30371005e133800908d611d42398017007e018c01a8461091e002c2a0816304c24254069855b0c3e023403a80cc802f11ac044400b8016007c1d88041002e00f404a4017806e006405f800b003e0ec40f38017003a035427587890dae00ec2d14017806201d400c8041006e02fc005801f002e006c04f805b134a31141f087850ea212d42c68686808300c40268075003626ba01dc0bb01ad00de0058479006200dc03a834e8063005c01883b1010e02744fd858d0012) (ReplayFast.packedGroup 4 0xd8001000a001c0078002800f0004018820b01ca097401b8029008d000e000800306d6001c00b801908d60052003c47108ce008404440058002003c00080030062030401b836b07620014133820b003a039412e82b50392011c00387b7009e096c76a8edf02a63baa003c03106d611c423a8009109900160058001000600c4168829b000a0094017400580160004001803106d611c423a8467004200140758309005d0016020920f02ad000e000837100360b040058001001e0be41b583b1055a000c070800d0052301c003801080070074022802b007a00ec0a980348003006c00080050302000c12e82b5003e22740114003800a000c2054005802600041d8870b05820b140c5801f000a11bc01940138002007c077400388f20006000800300260604106800b025600a402181b9060e0c244ec859d0176067c0db4013800600040058029061206041068475004e02d4009400980160c2417d85ef037e40dc02e84b300dd000e00080030012006600583070185002600082f9000606041d8840b05f2099c3db8043041608240258049001604ac0dc803f056a0c1c184853f07ea1aec85a81871fb600b44ec859b017a1cb44e4837502c9000e001800100160c240474003800211c4004847505f2013400583d905f60c24105825d15c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24741 : (runProg 6 (evenMask 217) (s24741,get4 s24741 0) p24741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4070,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5169 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2125,Z6286,Z2125,Z2125⟩,⟨Z2965,Z7106,Z2965,Z2965⟩⟩,⟨⟨(R u100 Z180 100),(R Z4490 u93 93),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1176 u88 88),(R Z5725 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,(R Z6603 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3235 63),Z7270,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4750 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1402 20),(R Z5872 u126 126),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2528 113),Z6752,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,(R Z7542 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u108 Z611 108),(R Z4919 u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1920 u102 102),Z6099,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6920,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3756,Z7814,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4138 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z5450 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2155,(R Z6386 u88 88),Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z7145 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4542 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1259 u26 26),(R (R Z5746 u96 96) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,(R Z6640 u104 104),Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z7311 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z470,Z4811,Z470,Z470⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5963,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),(R (R Z6799 u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3589,(R Z7566 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R Z696 u30 30),(R Z4998 u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 Z1938 38),Z6167,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2824 63),Z6979,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3828,Z7852,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4186 u78 78) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z985 20),Z5503,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2181,Z6459,Z2181,Z2181⟩,⟨Z3093,Z7180,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z315 15),Z4664,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5828,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u38 Z2368 38),Z6691,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3296 127),(R Z7370 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4857 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1712,Z6016,Z1712,Z1712⟩,⟨Z2593,Z6846,Z2593,Z2593⟩,⟨Z3639,Z7682,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z746 79),Z5040,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2019,Z6211,Z2019,Z2019⟩,⟨Z2875,(R Z7020 u104 104),Z2875,Z2875⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4362,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z5639,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6555,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3124,Z7225,Z3124,Z3124⟩⟩,⟨⟨Z369,Z4716,Z369,Z369⟩,⟨Z1370,(R Z5852 u126 126),Z1370,Z1370⟩,⟨Z2454,Z6721,Z2454,Z2454⟩,⟨Z3420,(R (R Z7505 u88 88) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z587 u44 44),(R Z4893 u126 126),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6067,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 Z2681 100),Z6889,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3696,Z7755,Z3696,Z3696⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5101 u78 78) u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2050,Z6248,Z2050,Z2050⟩,⟨Z2912,Z7051,Z2912,Z2912⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4080 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 (R u86 Z907 86) 90),(R Z5175 u78 78),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨Z2133,Z6344,Z2133,Z2133⟩,⟨(R Z2989 u26 26),Z7112,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z194,(R Z4508 u93 93),Z194,Z194⟩,⟨(R u20 Z1187 20),(R Z5730 u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2329,Z6615,Z2329,Z2329⟩,⟨(R u63 Z3244 63),(R Z7276 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4762 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1412 20),Z5890,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2532 113),Z6761,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R (R Z7548 u88 88) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z622 15),Z4959,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1926 38),(R Z6114 u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u38 Z2756 38),(R Z6947 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3761,(R Z7827 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4145 u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),(R Z5460 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u108 Z2165 108),(R Z6391 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3049 127),(R Z7154 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4551 u96 96) u126 126),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1277,(R Z5750 u96 96),Z1277,Z1277⟩,⟨(R u38 Z2356 38),(R Z6647 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3264,(R Z7317 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z483 u26 26),Z4836,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1627 u30 30),(R Z5975 u88 88),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2549 49),(R Z6805 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3596,Z7646,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z728 15),(R Z5008 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1942 38),(R Z6178 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2837 127),Z6997,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4322 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z989 20),(R Z5507 u126 126),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2212 u44 44),Z6472,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),Z7200,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),Z4680,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1330 90),Z5835,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6696,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3318,(R Z7380 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z539 79),Z4878,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1763 u102 102),Z6028,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2621 113),Z6861,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3645,Z7687,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z750 79),Z5045,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2027 u104 104),Z6220,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2882,Z7031,Z2882,Z2882⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4422 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u86 Z1120 86) 94),Z5647,(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨(R u108 Z2278 108),Z6560,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3162 127),Z7236,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z377,(R Z4728 u126 126),Z377,Z377⟩,⟨Z1381,(R Z5856 u126 126),Z1381,Z1381⟩,⟨Z2478,Z6729,Z2478,Z2478⟩,⟨Z3436,(R Z7510 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R Z591 u44 44),(R Z4897 u126 126),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1854 100),(R Z6075 u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2695 u84 84),Z6899,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3704,Z7765,Z3704,Z3704⟩⟩,⟨⟨(R u15 Z768 15),(R Z5125 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2086,Z6260,Z2086,Z2086⟩,⟨(R u49 Z2930 49),Z7062,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R Z5181 u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2141,(R Z6364 u88 88),Z2141,Z2141⟩,⟨(R u90 Z3001 90),Z7117,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4525 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,(R Z5735 u96 96),Z1192,Z1192⟩,⟨Z2341,Z6620,Z2341,Z2341⟩,⟨(R u127 Z3250 127),Z7288,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4767 u78 78) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1424 90),Z5915,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2536 113),Z6767,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R Z7553 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z4965 u126 126),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u38 Z1930 38),Z6139,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u86 Z2792 86),(R Z6955 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3765,(R Z7831 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4160 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z977 20),Z5482,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2171,(R Z6399 u88 88),Z2171,Z2171⟩,⟨(R u127 Z3057 127),Z7162,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4640,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1317 90),Z5818,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2360,Z6659,Z2360,Z2360⟩,⟨(R u63 Z3268 63),(R Z7336 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4846 u93 93),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5996,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6826,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3616,Z7651,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z734 15),Z5029,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1948 38),Z6195,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2847 127),Z7008,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4338,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5605 u96 96),Z1023,Z1023⟩,⟨(R u108 Z2219 108),Z6535,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3109 108),(R Z7207 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4692 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1338 90),Z5841,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6703,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R (R Z7404 u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z551 79),Z4883,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1787 u36 36),Z6035,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6867 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3672,Z7745,Z3672,Z3672⟩⟩,⟨⟨(R u79 Z755 79),Z5051,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z2033 38),Z6227,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2886,Z7036,Z2886,Z2886⟩,Z3882⟩⟩,⟨⟨⟨Z141,Z4460,Z141,Z141⟩,⟨Z1129,(R (R Z5656 u93 93) u96 96),Z1129,Z1129⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6567,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3188,Z7251,Z3188,Z3188⟩⟩,⟨⟨Z390,(R Z4740 u96 96),Z390,Z390⟩,⟨Z1389,Z5860,Z1389,Z1389⟩,⟨(R Z2504 u104 104),Z6738,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3455,(R (R Z7524 u88 88) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u108 Z601 108),Z4901,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6087,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2713 49),Z6905,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3719,(R Z7797 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5141 u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2108,(R Z6268 u104 104),Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R Z7085 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4118 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z963,(R Z5187 u78 78),Z963,Z963⟩,⟨Z2145,(R Z6372 u88 88),Z2145,Z2145⟩,⟨(R Z3012 u126 126),Z7133,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4536 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,(R Z5739 u96 96),Z1202,Z1202⟩,⟨Z2345,Z6627,Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z7292,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4806,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1471 u30 30),Z5947,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2540 113),Z6775,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3561,(R Z7562 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R Z692 u30 30),Z4987,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u38 Z1934 38),Z6156,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2811 63),Z6972,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3774,Z7841,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4174 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z981 20),Z5488,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u108 Z2176 108),Z6444,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3071,Z7172,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z305 15),Z4650,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5824,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2364,Z6668,Z2364,Z2364⟩,⟨(R u63 Z3272 63),Z7356,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4852 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6004 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6841 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3620,(R Z7669 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z742 79),Z5034,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2001,Z6204,Z2001,Z2001⟩,⟨Z2855,Z7015,Z2855,Z2855⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4354,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1059 86),Z5628,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2241,(R Z6543 u104 104),Z2241,Z2241⟩,⟨Z3115,(R Z7213 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z346 79),(R Z4708 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1345,Z5848,Z1345,Z1345⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6712,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3397,(R (R Z7494 u88 88) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z562,(R Z4888 u126 126),Z562,Z562⟩,⟨(R u100 Z1797 100),(R Z6046 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2647,Z6879,Z2647,Z2647⟩,⟨Z3689,(R Z7750 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z760 15),(R Z5056 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2040,(R Z6240 u88 88),Z2040,Z2040⟩,⟨(R (R Z2908 u88 88) u104 104),Z7043,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3976⟩⟩,⟨⟨⟨Z172,(R (R Z4470 u93 93) u96 96),Z172,Z172⟩,⟨Z1148,(R (R (R Z5662 u93 93) u96 96) u126 126),Z1148,Z1148⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6591,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3201 u30 30),Z7256,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4746,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1394,(R Z5865 u126 126),Z1394,Z1394⟩,⟨(R u49 Z2524 49),Z6746,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z7529 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u108 Z607 108),(R Z4914 u78 78),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1911,Z6092,Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6913,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3737,(R Z7802 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5146 u78 78) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2116,Z6280,Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R Z7092 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4050 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4072,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5171 u78 78) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2128,Z6288,Z2128,Z2128⟩,⟨Z2968,Z7108,Z2968,Z2968⟩⟩,⟨⟨(R u100 Z182 100),(R Z4496 u93 93),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1177 u88 88),(R Z5726 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,(R Z6604 u104 104),Z2319,Z2319⟩,⟨(R u63 Z3239 63),(R Z7272 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4753 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u20 Z1403 20),Z5879,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2529 113),Z6754,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R Z7543 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z612,(R (R Z4920 u78 78) u126 126),Z612,Z612⟩,⟨(R Z1922 u102 102),Z6103,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2750,(R Z6925 u104 104),Z2750,Z2750⟩,⟨Z3758,Z7817,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4140 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z5456 u96 96),Z969,Z969⟩,⟨Z2156,(R Z6387 u88 88),Z2156,Z2156⟩,⟨(R u63 Z3036 63),Z7150,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4544 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1260 u26 26),(R Z5747 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,(R Z6642 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z472,(R Z4812 u126 126),Z472,Z472⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5966,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6802 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3591,Z7622,Z3591,Z3591⟩⟩,⟨⟨(R Z697 u30 30),(R Z5000 u93 93),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1939 38),Z6168,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2826 63),Z6980,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4188 u78 78) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),Z5504,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2187,Z6460,Z2187,Z2187⟩,⟨(R Z3094 u44 44),(R Z7181 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z317 15),Z4668,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5832,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2375,Z6692,Z2375,Z2375⟩,⟨(R u127 Z3298 127),Z7374,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4858 u96 96) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1736 u36 36),Z6019,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2595 49),Z6847,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3641,Z7683,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z747 79),Z5042,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2022,Z6212,Z2022,Z2022⟩,⟨Z2878,(R Z7021 u104 104),Z2878,Z2878⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4364,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),Z5640,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u108 Z2275 108),Z6556,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3127 63),Z7228,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z372,(R Z4718 u126 126),Z372,Z372⟩,⟨Z1371,Z5853,Z1371,Z1371⟩,⟨(R Z2475 u44 44),Z6723,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3432,(R Z7506 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z588 u44 44),Z4894,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u100 Z1848 100),Z6070,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2685 100),Z6891,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3697,Z7758,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5116 u78 78) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2055 u36 36),Z6254,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2914 49),Z7052,(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R Z4002 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4092,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u86 Z908 86) 90),(R (R Z5177 u78 78) u126 126),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z2134,(R Z6354 u88 88),Z2134,Z2134⟩,⟨(R Z2990 u26 26),Z7114,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4510 u93 93) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1188 20),(R (R Z5731 u96 96) u126 126),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2330,Z6616,Z2330,Z2330⟩,⟨(R u63 Z3247 63),(R Z7277 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4764 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5891,Z1413,Z1413⟩,⟨(R u113 Z2533 113),Z6762,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3510,(R (R Z7549 u88 88) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z634 15),Z4962,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1927 38),(R Z6116 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2765 38),(R Z6949 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3762,(R Z7828 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4146 u78 78) u96 96),Z35,Z35⟩,⟨(R u20 Z974 20),(R Z5461 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u108 Z2166 108),(R Z6394 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3050 127),(R Z7157 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z4552 u96 96) u126 126),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1287 u93 93),(R (R Z5751 u96 96) u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u38 Z2357 38),(R Z6648 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3265 63),(R Z7318 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4837 u126 126),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1629 u30 30),Z5982,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2550 49),Z6819,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3613,Z7648,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z730 15),(R Z5009 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1943 38),(R Z6179 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2840 127),Z6998,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4324 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z990 20),(R Z5508 u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2214 u44 44),Z6479,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),(R Z7202 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z331 79),Z4684,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5838,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6699,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3320,(R Z7381 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z543 79),Z4879,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1765,Z6031,Z1765,Z1765⟩,⟨(R u113 Z2622 113),(R Z6863 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3647,Z7740,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z751 79),(R Z5046 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2028 u104 104),Z6222,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2883,Z7032,Z2883,Z2883⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4428 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1121 86),Z5648,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6562,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3164 127),Z7237,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z378,(R Z4732 u126 126),Z378,Z378⟩,⟨Z1382,Z5857,Z1382,Z1382⟩,⟨(R Z2479 u44 44),Z6731,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3437,(R Z7511 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u108 Z595 108),Z4898,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6076 u104 104),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2700,Z6900,Z2700,Z2700⟩,⟨Z3706,Z7766,Z3706,Z3706⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z5126 u78 78) u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2087,Z6262,Z2087,Z2087⟩,⟨(R u49 Z2932 49),Z7064,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,(R (R Z5182 u78 78) u126 126),Z937,Z937⟩,⟨Z2142,(R Z6368 u88 88),Z2142,Z2142⟩,⟨Z3005,Z7129,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z221 65),(R Z4527 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1199 20),(R Z5736 u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2342,Z6622,Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z7289,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4801 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1436 90),Z5923,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2537 113),Z6769,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3539,(R Z7554 u88 88),Z3539,Z3539⟩⟩,⟨⟨Z678,(R Z4980 u96 96),Z678,Z678⟩,⟨(R u38 Z1931 38),Z6140,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6956 u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3767,(R Z7832 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4164 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z978 20),Z5484,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u108 Z2173 108),Z6411,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3061 127),Z7167,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4644,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1318 90),Z5819,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2361,Z6660,Z2361,Z2361⟩,⟨(R u63 Z3269 63),Z7340,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4847 u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5998,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6827,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3617,(R Z7660 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z735 15),Z5030,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,Z6199,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z7009 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3858⟩⟩,⟨⟨⟨Z87,Z4342,Z87,Z87⟩,⟨(R Z1046 u22 22),(R Z5606 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2223 108),Z6538,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3111 108),(R (R Z7208 u88 88) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4694,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z5842 u126 126),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6704,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,(R Z7416 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z555 79),Z4885,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1788 u36 36),Z6036,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6868 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3680,Z7746,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z757 79),Z5052,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z2034 38),Z6231,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2896,Z7037,Z2896,Z2896⟩,Z3885⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4464,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1133,(R (R Z5659 u93 93) u96 96),Z1133,Z1133⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6568,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3194,Z7253,Z3194,Z3194⟩⟩,⟨⟨(R Z400 u88 88),Z4743,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1390,(R Z5861 u126 126),Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R Z6741 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R Z7525 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u108 Z604 108),(R Z4902 u126 126),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6088,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2727 113),Z6907,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3722,(R Z7799 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z811,(R (R Z5142 u78 78) u96 96),Z811,Z811⟩,⟨Z2109,Z6270,Z2109,Z2109⟩,⟨(R u113 Z2947 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4120 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5188 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2146,(R (R Z6373 u88 88) u104 104),Z2146,Z2146⟩,⟨(R u63 Z3019 63),Z7134,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4537 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R Z5740 u96 96),Z1235,Z1235⟩,⟨Z2347,(R Z6631 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R Z7307 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4807,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1553,Z5955,Z1553,Z1553⟩,⟨Z2541,Z6776,Z2541,Z2541⟩,⟨Z3572,(R Z7563 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z693,Z4988,Z693,Z693⟩,⟨(R u38 Z1935 38),Z6159,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2814 63),Z6974,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3793,Z7849,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4176 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z982 20),Z5490,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u108 Z2177 108),Z6454,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3075,(R Z7174 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z308 15),Z4656,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1322 90),Z5825,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u38 Z2365 38),Z6671,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3273 63),Z7359,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z512,(R Z4853 u96 96),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6007,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),Z6842,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3632,(R Z7670 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z743 79),Z5036,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2003,(R Z6206 u104 104),Z2003,Z2003⟩,⟨Z2860,(R Z7016 u104 104),Z2860,Z2860⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4356,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1075 u93 93),Z5634,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u108 Z2269 108),(R Z6544 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3116 108),(R Z7214 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z353,Z4710,Z353,Z353⟩,⟨Z1364,(R Z5849 u126 126),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6714,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,(R Z7497 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z565,Z4890,Z565,Z565⟩,⟨(R u100 Z1798 100),Z6054,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u20 Z2665 20),Z6881,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3690,(R Z7751 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5091 u78 78) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z2044 38),Z6242,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7046 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4472 u93 93) u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1154,(R Z5689 u93 93),Z1154,Z1154⟩,⟨(R u108 Z2291 108),Z6595,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3203 u30 30),(R Z7265 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4747,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u20 Z1399 20),Z5869,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2525 113),Z6747,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R Z7530 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z608,(R Z4915 u78 78),Z608,Z608⟩,⟨Z1912,Z6094,Z1912,Z1912⟩,⟨(R u113 Z2738 113),Z6914,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3738,Z7807,Z3738,Z3738⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5147 u78 78) u96 96) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2119,Z6282,Z2119,Z2119⟩,⟨(R u113 Z2956 113),(R Z7093 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4052 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4074 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5172 u78 78),Z864,Z864⟩,⟨Z2130,Z6290,Z2130,Z2130⟩,⟨Z2976,Z7110,Z2976,Z2976⟩⟩,⟨⟨(R u100 Z185 100),(R Z4500 u93 93),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1179 u88 88),(R Z5728 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2326,Z6607,Z2326,Z2326⟩,⟨(R u63 Z3241 63),(R Z7274 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4757 u78 78) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z5883,Z1404,Z1404⟩,⟨(R u113 Z2530 113),(R Z6757 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z7544 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z618,(R Z4955 u96 96),Z618,Z618⟩,⟨Z1923,Z6104,Z1923,Z1923⟩,⟨Z2753,Z6929,Z2753,Z2753⟩,⟨Z3759,(R Z7821 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4142 u78 78) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R Z5457 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u108 Z2163 108),(R Z6388 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3037 63),Z7151,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,(R Z4548 u96 96),Z244,Z244⟩,⟨(R u90 Z1264 90),(R Z5748 u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2353 38),(R Z6643 u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3262 127),(R Z7314 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4827 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5968,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6803 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3593,Z7644,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z726 15),(R Z5004 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1940 38),Z6170,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2829,Z6993,Z2829,Z2829⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4318,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z987 20),(R Z5505 u126 126),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2189,(R Z6466 u104 104),Z2189,Z2189⟩,⟨(R Z3095 u44 44),Z7184,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4672 u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5833,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R (R Z2395 u102 102) u126 126),Z6694,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7375,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u15 Z525 15),Z4876,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u100 Z1752 100),Z6023,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2597 49),(R Z6856 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3642,Z7684,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z748 79),Z5043,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2024 u104 104),Z6218,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2880,Z7023,Z2880,Z2880⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4366 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1112 86),(R Z5642 u126 126),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6558,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3128 63),(R Z7231 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z374,(R Z4720 u126 126),Z374,Z374⟩,⟨Z1375,Z5854,Z1375,Z1375⟩,⟨(R Z2476 u44 44),(R Z6724 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3433,(R Z7508 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z589 u44 44),Z4895,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6071,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 Z2687 100),Z6893,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3699,Z7763,Z3699,Z3699⟩⟩,⟨⟨(R u15 Z766 15),(R Z5121 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,Z6255,Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z7054 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5179 u78 78),Z917,Z917⟩,⟨Z2135,(R Z6362 u88 88),Z2135,Z2135⟩,⟨Z2994,Z7115,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4512 u93 93) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1189 20),(R Z5732 u96 96),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2331,Z6618,Z2331,Z2331⟩,⟨(R u127 Z3248 127),Z7282,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4765 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1414 20),Z5903,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2534 113),Z6763,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,(R (R Z7550 u88 88) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z657 79),Z4963,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1928 38),Z6131,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2767 38),(R Z6951 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3763,(R Z7829 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4147 u78 78) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z975 20),(R Z5462 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2167,(R Z6395 u88 88),Z2167,Z2167⟩,⟨(R u127 Z3051 127),Z7159,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4624,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5752 u96 96) u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2358,(R Z6651 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z7319 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4838 u93 93) u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1630 u30 30),Z5991,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2551 49),(R Z6822 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3614,Z7649,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z731 15),(R Z5010 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1944 38),Z6186,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2841 127),Z6999,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4326 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z992 20),(R Z5601 u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u108 Z2217 108),Z6482,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,(R Z7203 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z334 79),Z4688,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5839,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6700,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3323,Z7387,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z544 79),Z4880,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1782,Z6032,Z1782,Z1782⟩,⟨(R u113 Z2623 113),(R Z6865 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3649,(R Z7741 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z753 79),Z5047,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2029,Z6223,Z2029,Z2029⟩,⟨Z2884,Z7033,Z2884,Z2884⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4448,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),Z5650,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u108 Z2281 108),Z6563,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3175 u93 93) u126 126),Z7249,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨Z379,(R Z4733 u78 78),Z379,Z379⟩,⟨Z1387,Z5858,Z1387,Z1387⟩,⟨(R u108 Z2492 108),(R Z6734 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3451,(R Z7522 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z599,Z4899,Z599,Z599⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6079,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2701 49),Z6901,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3716,Z7767,Z3716,Z3716⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z5132 u78 78) u93 93),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2104,Z6264,Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z7067,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R Z5183 u78 78),Z960,Z960⟩,⟨Z2143,(R Z6370 u88 88),Z2143,Z2143⟩,⟨(R u90 Z3006 90),(R Z7130 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4528 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z1200 20),(R (R Z5737 u96 96) u126 126),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2343,Z6623,Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z7290,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4802 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5931,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2538 113),Z6771,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3553,(R Z7556 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z684,Z4983,Z684,Z684⟩,⟨(R u38 Z1932 38),(R Z6143 u104 104),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2806,(R Z6957 u88 88),Z2806,Z2806⟩,⟨Z3771,Z7838,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4168 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z979 20),Z5485,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u108 Z2174 108),(R Z6423 u104 104),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3062 127),Z7169,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4646 u126 126),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5820,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u38 Z2362 38),Z6663,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3270 63),Z7341,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4848 u93 93) u126 126),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6000,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2571 113),Z6828,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3618,Z7663,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z737 15),Z5032,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1978,Z6200,Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z7012,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3860⟩⟩,⟨⟨⟨Z88,Z4346,Z88,Z88⟩,⟨(R u86 Z1052 86),(R (R Z5607 u96 96) u126 126),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2224 108),Z6539,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3113 108),(R Z7211 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4696,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,Z5843,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6707,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R Z7489 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z556 79),Z4886,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1789 u36 36),Z6038,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),Z6873,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,Z7747,Z3684,Z3684⟩⟩,⟨⟨Z758,(R Z5053 u126 126),Z758,Z758⟩,⟨Z2038,Z6232,Z2038,Z2038⟩,⟨(R Z2906 u104 104),(R Z7039 u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3915⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4466 u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1139,(R (R Z5660 u93 93) u96 96),Z1139,Z1139⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6575 u104 104),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3198,Z7254,Z3198,Z3198⟩⟩,⟨⟨(R Z401 u104 104),Z4744,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1392,(R Z5862 u126 126),Z1392,Z1392⟩,⟨(R u49 Z2511 49),Z6742,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3458,(R Z7527 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z605,(R Z4903 u126 126),Z605,Z605⟩,⟨Z1871,Z6090,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6909,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3733,(R Z7800 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5144 u78 78) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2110,Z6272,Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R Z7089 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4046 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4130 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),(R (R Z5189 u78 78) u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2153,(R (R Z6374 u88 88) u104 104),Z2153,Z2153⟩,⟨(R u63 Z3023 63),Z7135,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4538 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1247,(R (R Z5742 u96 96) u126 126),Z1247,Z1247⟩,⟨Z2348,(R Z6632 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z7308 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z455,Z4809,Z455,Z455⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5959,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6794 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3575,(R Z7564 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R Z694 u30 30),Z4989,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1936 38),Z6163,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2815 63),(R Z6975 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3820,Z7850,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4180 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z983 20),Z5491,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2179,Z6455,Z2179,Z2179⟩,⟨Z3086,Z7176,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),Z4658,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1323 90),Z5826,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u38 Z2366 38),Z6672,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3274 63),Z7360,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4855 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6008,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z6844,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3633,(R Z7671 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z744 79),Z5038,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,(R Z6207 u104 104),Z2015,Z2015⟩,⟨Z2866,(R Z7018 u104 104),Z2866,Z2866⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4358,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z5636,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6547,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u108 Z3117 108),(R Z7220 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z365,Z4712,Z365,Z365⟩,⟨Z1366,Z5850,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6717 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,(R Z7498 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z576,Z4891,Z576,Z576⟩,⟨Z1808,Z6062,Z1808,Z1808⟩,⟨(R Z2668 u36 36),Z6882,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3691,(R Z7752 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z762 15),(R Z5098 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z2045 38),Z6244,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7047,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4484 u93 93),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1155,(R Z5690 u93 93),Z1155,Z1155⟩,⟨Z2295,Z6596,Z2295,Z2295⟩,⟨(R u63 Z3233 63),Z7268,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4748,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1400,(R Z5870 u126 126),Z1400,Z1400⟩,⟨(R u113 Z2526 113),Z6748,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,(R (R Z7532 u88 88) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u108 Z609 108),(R Z4916 u78 78),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1918 u102 102),Z6095,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2739 113),Z6915,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3739,Z7812,Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5166 u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2121,Z6283,Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z7094 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4076 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5174 u78 78),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2131,Z6292,Z2131,Z2131⟩,⟨Z2977,(R Z7111 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R Z188 u84 84),(R Z4504 u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1180 u88 88),(R Z5729 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2328,Z6614,Z2328,Z2328⟩,⟨(R u63 Z3242 63),(R Z7275 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4761 u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1411 20),Z5887,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2531 113),Z6760,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z7546 u88 88) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z621 15),Z4958,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1925 38),Z6106,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2755,Z6930,Z2755,Z2755⟩,⟨Z3760,(R Z7822 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4144 u78 78) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z972 20),(R Z5458 u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u108 Z2164 108),(R Z6390 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3045 127),(R Z7152 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,(R (R Z4550 u96 96) u126 126),Z247,Z247⟩,⟨(R u90 Z1265 90),(R (R Z5749 u96 96) u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2355,(R Z6644 u104 104),Z2355,Z2355⟩,⟨(R u127 Z3263 127),(R Z7316 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4834,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5974 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6804 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3595,(R Z7645 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z727 15),(R Z5005 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1941 38),Z6172,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2834 127),(R Z6994 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z988 20),Z5506,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2209,(R Z6468 u104 104),Z2209,Z2209⟩,⟨(R Z3096 u44 44),Z7185,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4678,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1329 90),(R Z5834 u126 126),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6695,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3317,(R Z7379 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z531 15),Z4877,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1753 100),Z6027,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2598 49),Z6860,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3644,Z7685,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z749 79),Z5044,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2025 u104 104),Z6219,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2881,Z7026,Z2881,Z2881⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4368 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z5643,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6559,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3140 63),Z7235,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z376,Z4724,Z376,Z376⟩,⟨Z1376,Z5855,Z1376,Z1376⟩,⟨(R Z2477 u44 44),Z6727,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3434,(R Z7509 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z590 u44 44),Z4896,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6072,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2690 100),Z6895,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3703,Z7764,Z3703,Z3703⟩⟩,⟨⟨(R u15 Z767 15),(R Z5123 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2084,Z6256,Z2084,Z2084⟩,⟨(R u49 Z2921 49),Z7058,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z922 20),(R Z5180 u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2136,(R Z6363 u88 88),Z2136,Z2136⟩,⟨(R u90 Z2995 90),Z7116,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4524 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1190,(R Z5734 u96 96),Z1190,Z1190⟩,⟨Z2338,Z6619,Z2338,Z2338⟩,⟨(R u127 Z3249 127),Z7287,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4766 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1423 90),Z5907,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2535 113),(R Z6765 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3525,(R (R Z7551 u88 88) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z659 79),Z4964,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1929 38),Z6132,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u86 Z2783 86),(R (R Z6952 u88 88) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3764,(R Z7830 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4148 u78 78) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z976 20),(R (R Z5463 u96 96) u126 126),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2169,(R Z6398 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3056 127),Z7160,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u38 Z265 38),Z4636,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u90 Z1316 90),Z5817,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u38 Z2359 38),(R Z6652 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3267 63),Z7333,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4842 u93 93),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1631,Z5995,Z1631,Z1631⟩,⟨(R u113 Z2568 113),Z6825,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3615,Z7650,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5011 u96 96) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1945 38),Z6194,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2846 127),Z7000,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4328 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z995 20),(R Z5604 u96 96),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u108 Z2218 108),Z6487,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3107 108),(R Z7205 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4690 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5840,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2401,Z6702,Z2401,Z2401⟩,⟨Z3324,Z7395,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),Z4881,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1786 u36 36),Z6034,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6866 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3651,Z7744,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z754 79),(R Z5050 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z2032 38),Z6226,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2885,Z7034,Z2885,Z2885⟩,Z3881⟩⟩,⟨⟨⟨Z139,Z4456,Z139,Z139⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z5655 u93 93) u96 96),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6564,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3182,(R Z7250 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z380,(R Z4739 u93 93),Z380,Z380⟩,⟨Z1388,(R Z5859 u126 126),Z1388,Z1388⟩,⟨(R u108 Z2493 108),Z6736,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3452,(R Z7523 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u108 Z600 108),(R Z4900 u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u100 Z1860 100),Z6086,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2707 49),(R Z6903 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3718,Z7768,Z3718,Z3718⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5140 u78 78) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2105,(R Z6266 u104 104),Z2105,Z2105⟩,⟨(R u113 Z2943 113),(R Z7083 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R (R Z5186 u78 78) u126 126),Z961,Z961⟩,⟨Z2144,(R Z6371 u88 88),Z2144,Z2144⟩,⟨(R u90 Z3007 90),Z7131,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4532 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1201 20),(R Z5738 u96 96),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2344,Z6624,Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z7291,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4805,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1470 u30 30),Z5939,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2539 113),(R Z6772 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3560,(R Z7561 u88 88),Z3560,Z3560⟩⟩,⟨⟨Z689,Z4984,Z689,Z689⟩,⟨(R u38 Z1933 38),Z6147,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2808 63),(R Z6958 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3773,Z7839,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4172 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z980 20),Z5486,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u108 Z2175 108),Z6443,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3063 127),Z7171,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,(R Z4648 u126 126),Z300,Z300⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5822 u126 126),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u38 Z2363 38),Z6667,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3271 63),(R Z7355 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4851 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6003 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),Z6840,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3619,Z7665,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z741 15),Z5033,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1983,Z6203,Z1983,Z1983⟩,⟨(R u127 Z2852 127),Z7014,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4348,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1053 86),Z5625,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2229,Z6540,Z2229,Z2229⟩,⟨(R u108 Z3114 108),(R Z7212 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4704,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1344,Z5847,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6711,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z7491 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z557 79),Z4887,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1796 100),Z6040,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2636 113),Z6878,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,(R Z7748 u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z759 15),Z5054,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2039,(R Z6238 u88 88),Z2039,Z2039⟩,⟨(R Z2907 u88 88),Z7041,(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R Z3927 u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4468 u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1145,(R (R Z5661 u93 93) u96 96),Z1145,Z1145⟩,⟨(R u108 Z2287 108),Z6587,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3200 u30 30),Z7255,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4745,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1393,Z5864,Z1393,Z1393⟩,⟨(R u49 Z2515 49),Z6745,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R Z7528 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4910 u78 78) u96 96),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u38 Z1873 38),Z6091,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2732 113),(R Z6910 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3735,(R Z7801 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5145 u78 78) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2115,Z6278,Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R Z7091 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4132 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z5443 u93 93) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2154,(R Z6379 u88 88),Z2154,Z2154⟩,⟨(R u63 Z3024 63),Z7136,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4540 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1248,(R Z5743 u96 96),Z1248,Z1248⟩,⟨(R u38 Z2350 38),(R Z6639 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3258 127),(R Z7310 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z459,Z4810,Z459,Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5962,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6796 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3578,(R Z7565 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4991 u93 93) u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z1937 38),Z6164,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2821 63),Z6978,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3823,Z7851,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4184 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z984 20),Z5492,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2180,Z6456,Z2180,Z2180⟩,⟨(R Z3092 u44 44),Z7178,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),Z4660,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1324 90),(R Z5827 u126 126),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2367,Z6690,Z2367,Z2367⟩,⟨(R u127 Z3295 127),Z7361,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4856 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6014,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),Z6845,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3637,Z7677,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z745 79),Z5039,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,(R Z6208 u104 104),Z2016,Z2016⟩,⟨Z2871,(R Z7019 u104 104),Z2871,Z2871⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4360,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1108 86),Z5638,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 Z2272 108),Z6548,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3119,Z7224,Z3119,Z3119⟩⟩,⟨⟨Z366,Z4714,Z366,Z366⟩,⟨Z1369,(R Z5851 u126 126),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6719,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,(R Z7502 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z579,Z4892,Z579,Z579⟩,⟨Z1817,Z6063,Z1817,Z1817⟩,⟨(R u100 Z2679 100),Z6883,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3694,(R Z7753 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u15 Z763 15),(R Z5099 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z2046 38),Z6246,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7050,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3990⟩⟩,⟨⟨⟨Z178,(R Z4488 u93 93),Z178,Z178⟩,⟨Z1168,(R Z5694 u93 93),Z1168,Z1168⟩,⟨Z2300,Z6599,Z2300,Z2300⟩,⟨(R u63 Z3234 63),Z7269,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z406,Z4749,Z406,Z406⟩,⟨Z1401,(R Z5871 u126 126),Z1401,Z1401⟩,⟨(R u113 Z2527 113),(R Z6750 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R (R Z7539 u88 88) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u108 Z610 108),(R Z4917 u78 78),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1919 u102 102),Z6096,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6918 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3741,Z7813,Z3741,Z3741⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5168 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,Z6284,Z2122,Z2122⟩,⟨Z2961,Z7101,Z2961,Z2961⟩,Z4064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24741 ok24741)
