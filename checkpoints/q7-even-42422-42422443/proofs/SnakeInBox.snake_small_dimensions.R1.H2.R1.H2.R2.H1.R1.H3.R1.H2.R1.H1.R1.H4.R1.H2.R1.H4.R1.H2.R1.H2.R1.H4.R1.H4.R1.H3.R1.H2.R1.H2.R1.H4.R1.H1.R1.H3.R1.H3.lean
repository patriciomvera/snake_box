import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s36767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 7748371182666264117268) (lf 57349)) (node (lf 1269911) (lf 105564055715904) (lf 8117459206319666413624) (lf 1269911)) (node (lf 1597507) (lf 7084324435803647606824) (lf 1597507) (lf 1597507)) (node (lf 15906726061) (lf 91265841102886) (lf 15906726061) (lf 15906726061))) (node (node (lf 9740061023700435124228) (lf 3277149) (lf 93469494558756) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 702640712478588944) (lf 1044956066809086032) (lf 31338833158153)) (node (lf 131405532717255) (lf 9297996777246626889772) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867109) (lf 108858027147334) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 882796790993616934) (lf 7600842263877932630150)) (node (lf 131403384971407) (lf 927827290380009496) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980353243) (lf 100061330178102) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 909818389160312840) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428900450345598984) (lf 92369916461096) (lf 108864805060676) (lf 10330428900450345598984)) (node (lf 66524816023607) (lf 119854821228568) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274535) (lf 81370235961352) (lf 7047274535) (lf 7047274535)) (node (lf 3260685) (lf 9002677717688710758412) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3440961) (lf 9932603412) (lf 1204359)) (node (lf 12953329809) (lf 981897981551394894) (lf 108857020432444) (lf 12953329809)) (node (lf 1613957) (lf 8855256902879259574312) (lf 1613957) (lf 1613957)) (node (lf 16175194347) (lf 778300) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 3260777) (lf 801730898994544676) (lf 10403029131)) (node (lf 32438747504683) (lf 6420241635954756255760) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 1135001672419557420) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 1044956066809110620) (lf 16577781943) (lf 16577781943))) (node (node (lf 10738606220) (lf 107212852920344) (lf 8707854085975643488294) (lf 10738606220)) (node (lf 16308986035) (lf 783720896249823256) (lf 16308986035) (lf 16308986035)) (node (lf 827459) (lf 102262635135034) (lf 827459) (lf 827459)) (node (lf 974943) (lf 97860561813512) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 1135001672419401772) (lf 120959835799626) (lf 14698111115)) (node (lf 33539064487979) (lf 7084324429206577840156) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642341) (lf 6375997448) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424537) (lf 9395732492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 9002839851673342902292) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 138549404860502) (lf 1062977062656868412) (lf 10773348923200854310916)) (node (lf 12175328519692063694914) (lf 927833887987056680) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 15839256684) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997286160605194) (lf 3506545) (lf 8560172045895129923620) (lf 9887652997286160605194)) (node (lf 8633913991695749628042) (lf 819734302790434832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 7600923345159537033262) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 738671705165299720) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 138551552344088) (lf 882798990822244394) (lf 14161436819)) (node (lf 16443023509) (lf 95665565057048) (lf 16443023509) (lf 16443023509)) (node (lf 1925315) (lf 105561170034752) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 127550328635400) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280076) (lf 1135014320159031342) (lf 129757942218856) (lf 85837127663781805736280076)) (node (lf 35738222026797) (lf 7084387479601361141788) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449976939) (lf 909832137485139980) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 8560090967907697573900) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 945837291111841812) (lf 4764852231)) (node (lf 127004935774343) (lf 819734300642705424) (lf 8560235113882099269700) (lf 127004935774343)) (node (lf 14832722061) (lf 7084333445201925619756) (lf 14832722061) (lf 14832722061)) (node (lf 8255332403) (lf 891820484734795844) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973579) (lf 3187075) (lf 97867675353126) (lf 1140973579)) (node (lf 130303739125901) (lf 79172890951696) (lf 130303739125901) (lf 130303739125901)) (node (lf 990912328639266970) (lf 95665565384750) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727732084845) (lf 90163980304392) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910023) (lf 89620667351068) (lf 111063023042616) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 105558888153112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6778560549) (lf 131948912230484) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 115454224498696) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 927848738104918074) (lf 990889780731052082) (lf 270363)) (node (lf 516143) (lf 927827293198991388) (lf 516143) (lf 516143)) (node (lf 9224444023324234301610) (lf 990873288258060308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375405) (lf 7748515293456293724172) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548869) (lf 3391803) (lf 7231871355800711905300) (lf 548869)) (node (lf 1564815) (lf 1080969474624847936) (lf 1044936275599687736) (lf 1564815)) (node (lf 680003) (lf 8043555127638289121320) (lf 680003) (lf 680003)) (node (lf 16980484325) (lf 882810541734133802) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 3162467) (lf 101166076067876) (lf 1138699)) (node (lf 10920940896786378424328) (lf 9297861653864642740240) (lf 9003002015344788996178) (lf 10920940896786378424328)) (node (lf 130855776895118) (lf 8043645201829859950636) (lf 130855776895118) (lf 130855776895118)) (node (lf 13724936101522781798484) (lf 990902975072010314) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 44531361898505) (lf 819744752043212816) (lf 1044926379994873894) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 774711497837576216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353181) (lf 981884780365398070) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975724) (lf 11945787400) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3959660571) (lf 837764099630121004) (lf 120959433146436) (lf 3959660571)) (node (lf 35737953443865) (lf 138546787581976) (lf 35737953443865) (lf 35737953443865)) (node (lf 16577798375) (lf 1564680) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 738667308729532428) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3547567) (lf 9932767252) (lf 1335435)) (node (lf 319523) (lf 13086933076) (lf 1044946171204288572) (lf 319523)) (node (lf 12027664488512300269574) (lf 837761895305265192) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943823) (lf 13288333382) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 3195245) (lf 7748461263454904713252) (lf 13624270987)) (node (lf 102816082665643) (lf 774698306382430224) (lf 102816082665643) (lf 102816082665643)) (node (lf 133055068520594) (lf 9298239971626505338924) (lf 133055068520594) (lf 133055068520594)) (node (lf 70926621122665) (lf 738667307118723080) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570207763) (lf 107214597963800) (lf 111062083518506) (lf 5570207763)) (node (lf 133602945163411) (lf 94563637493784) (lf 133602945163411) (lf 133602945163411)) (node (lf 876611) (lf 1135009369001230394) (lf 876611) (lf 876611)) (node (lf 2105591) (lf 101159096745992) (lf 2105591) (lf 2105591))) (node (node (lf 15944730714125) (lf 878307492130979886) (lf 14093533264) (lf 15944730714125)) (node (lf 67623924949035) (lf 8855211860285916020764) (lf 67623924949035) (lf 67623924949035)) (node (lf 13282160193960349040680) (lf 129755190755336) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244315) (lf 9395896332) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 882786896194338836) (lf 10000375941)) (node (lf 11611185285) (lf 119859854639194) (lf 909834882237677636) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 1080956277062533160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303419347177) (lf 1062947375842844722) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731940491) (lf 3228021) (lf 945846087204864036) (lf 9731940491)) (node (lf 59926403964965) (lf 837748701165731856) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248573974) (lf 8855301942174068244526) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 882786895388639240) (lf 8255135803) (lf 8255135803))) (node (node (lf 46730922074131) (lf 783715955829489692) (lf 101167015591986) (lf 46730922074131)) (node (lf 1098979476094877844) (lf 927841584031383576) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1597603) (lf 9298239982621621616704) (lf 1597603) (lf 1597603)) (node (lf 17249050865) (lf 107757508788232) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230805) (lf 927841589735833654) (lf 882803388063383602) (lf 121506572230805)) (node (lf 68723570860077) (lf 8855274910680699322396) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255266891) (lf 990868890211549196) (lf 8255266891) (lf 8255266891)) (node (lf 3260709) (lf 8117396131735627300876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 8117513229723985657876) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 79170474541072) (lf 8707854102468317904964) (lf 6715398561535624495238)) (node (lf 15906414733) (lf 9297942734051098345516) (lf 15906414733) (lf 15906414733)) (node (lf 16443662547) (lf 107758515519556) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239495) (lf 3416479) (lf 108862791794726) (lf 3154239495)) (node (lf 1062944631225090188) (lf 1134986279256768528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1810525) (lf 1080959576134516782) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 90165322481672) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 1080953531236483100) (lf 127555697705016) (lf 5838921751)) (node (lf 135802102669479) (lf 1135012667535654936) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638241445) (lf 119854821228628) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 1044950569250865160) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 107214866661434) (lf 8707908135768241799218) (lf 221207)) (node (lf 1564847) (lf 85769960718364) (lf 1564847) (lf 1564847)) (node (lf 68727060930661) (lf 11006631972) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408175) (lf 9002893890470824935436) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548875) (lf 3178813) (lf 7231889370199221420052) (lf 548875)) (node (lf 2214830097) (lf 105561169879104) (lf 8707908139066776682552) (lf 2214830097)) (node (lf 1728707) (lf 783718699776720936) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 990885382885965866) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3309923) (lf 111061680865316) (lf 5033271307)) (node (lf 128105521160357) (lf 6862945479326081286160) (lf 9003074085033454960744) (lf 128105521160357)) (node (lf 184725470322766) (lf 927836086876094508) (lf 184725470322766) (lf 184725470322766)) (node (lf 138554908754148) (lf 127550328922192) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10035172900632860393480) (lf 89619862028304) (lf 882796791798988838) (lf 10035172900632860393480)) (node (lf 11289668611578869858322) (lf 864783491727163416) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 778319) (lf 7600923351756606799930) (lf 778319) (lf 778319)) (node (lf 1153060609204256988) (lf 13288128520) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85232590957988797898440714) (lf 107213927120940) (lf 13288210502) (lf 85232590957988797898440714)) (node (lf 11511056563710617518104) (lf 6862945485923151052828) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16040911015) (lf 12818284552) (lf 16040911015) (lf 16040911015)) (node (lf 3490067) (lf 91268860657676) (lf 3490067) (lf 3490067)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 129752305074196) (lf 7158066364012550996100)) (node (lf 1368227) (lf 131954482479188) (lf 127550328799292) (lf 1368227)) (node (lf 13893165191) (lf 7600923341861002149928) (lf 13893165191) (lf 13893165191)) (node (lf 16040714415) (lf 1564752) (lf 16040714415) (lf 16040714415))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 90165322678308) (lf 7453250302387237781643)) (node (lf 129205167038635) (lf 7084333429808762830864) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 819750797746552878) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 76969840574472) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 107215269134360) (lf 129753781469226) (lf 10134659219)) (node (lf 12416606357) (lf 819750793317302296) (lf 12416606357) (lf 12416606357)) (node (lf 1990885) (lf 9298086860234290741312) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 945857082320945160) (lf 2056431) (lf 2056431))) (node (node (lf 51129505521685) (lf 107214061338670) (lf 16375513168) (lf 51129505521685)) (node (lf 102816351084699) (lf 783712102706954268) (lf 102816351084699) (lf 102816351084699)) (node (lf 16175145191) (lf 738667311078342668) (lf 16175145191) (lf 16175145191)) (node (lf 3473693) (lf 129751768203276) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 8707745989688981749780) (lf 13221666949)) (node (lf 30239724216359) (lf 131954482544752) (lf 8707773037675025088580) (lf 30239724216359)) (node (lf 15772377291) (lf 92367030501416) (lf 15772377291) (lf 15772377291)) (node (lf 140753663541480) (lf 107764957872188) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 95118293082253) (lf 3252619) (lf 9003001990056021557284) (lf 95118293082253)) (node (lf 33538124849165) (lf 864770299064221712) (lf 33538124849165) (lf 33538124849165)) (node (lf 67626072694811) (lf 927837188803641390) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980598971) (lf 945837291111350280) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046451145187346) (lf 837759151358033948) (lf 115460666966066) (lf 10182981046451145187346)) (node (lf 31339772796967) (lf 100063611633688) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852597349) (lf 1080977167783460942) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 1062957271447273480) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682637) (lf 981891933365026870) (lf 7748515314347014651954) (lf 121506840682637)) (node (lf 68723839311901) (lf 864776895999770652) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846266603) (lf 747678908379611156) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 891789696731414540) (lf 3211559) (lf 3211559)))) (node (node (node (lf 891803995751956615) (lf 3490135) (lf 91270471270436) (lf 891803995751956615)) (node (lf 8486322024707295297670) (lf 79172890460176) (lf 9003074065242245660740) (lf 8486322024707295297670)) (node (lf 129755929673868) (lf 819749695953223724) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846315731) (lf 1044942872669356095) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 3359103) (lf 127554489745446) (lf 9731956871)) (node (lf 1433647) (lf 9298239956233342550032) (lf 1433647) (lf 1433647)) (node (lf 68725718556701) (lf 9297996782744185028662) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 1098968476816801800) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 13288128572) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 1135020364117164056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443547845) (lf 138546787582036) (lf 16443547845) (lf 16443547845)) (node (lf 3260681) (lf 1062977062656868360) (lf 3260681) (lf 3260681))) (node (node (lf 188431) (lf 102265521111098) (lf 1044936275599523896) (lf 188431)) (node (lf 11806492703664705601592) (lf 1134992876326535196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110016824881924623630630956) (lf 909832139095752740) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227955) (lf 1062926485121794060) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3326269) (lf 8117333085738890510356) (lf 1204357)) (node (lf 4362346513) (lf 113260637093966) (lf 1044942872669356092) (lf 4362346513)) (node (lf 1459221259480481796) (lf 9297942731852075089960) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 12819300408) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033385995) (lf 3539303) (lf 127554355527716) (lf 5033385995)) (node (lf 1044936279962468516) (lf 756683908007133200) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1728595) (lf 1080958476085788716) (lf 1728595) (lf 1728595)) (node (lf 7986896983) (lf 990907373118521426) (lf 7986896983) (lf 7986896983))) (node (node (lf 87970662170764) (lf 107212048367632) (lf 9002893904764476096550) (lf 87970662170764)) (node (lf 12550856883) (lf 981877083783626776) (lf 12550856883) (lf 12550856883)) (node (lf 17181671584) (lf 9298023806540972556346) (lf 17181671584) (lf 17181671584)) (node (lf 1056863) (lf 14764703752) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 94568939716652) (lf 129755660517446) (lf 14698127515)) (node (lf 12416639145) (lf 8043537106642709839900) (lf 12416639145) (lf 12416639145)) (node (lf 9076870068535266164902) (lf 108858027065352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 6789167508031340363788) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 801722102901522452) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 138551552344148) (lf 1044950569250865212) (lf 10773096719422698307588)) (node (lf 1908935) (lf 8855301938875533361192) (lf 1908935) (lf 1908935)) (node (lf 62129856913489) (lf 14765514844) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 24740957888517) (lf 3408241) (lf 1062939679261163556) (lf 24740957888517)) (node (lf 6862972516324592599178) (lf 783705508053106704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158293) (lf 8043618181331607306286) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125199416) (lf 76971182751752) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013723795) (lf 119859854393368) (lf 882798990016872490) (lf 12013723795)) (node (lf 16443138197) (lf 95663149137944) (lf 16443138197) (lf 16443138197)) (node (lf 1990887) (lf 105561170018368) (lf 1990887) (lf 1990887)) (node (lf 1153058960071049406) (lf 107756703416328) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 51131384569869) (lf 1080959575597277230) (lf 134154512400466) (lf 51131384569869)) (node (lf 1126004372998078634) (lf 6863008536317934354460) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241449) (lf 882810539720867852) (lf 15638241449) (lf 15638241449)) (node (lf 3408159) (lf 7305712370893166362636) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3260753) (lf 909808493958610964) (lf 1543577607)) (node (lf 96218610196615) (lf 702640708586242064) (lf 1044942872669454404) (lf 96218610196615)) (node (lf 14832722117) (lf 1080956277599633448) (lf 14832722117) (lf 14832722117)) (node (lf 8255348851) (lf 129749620351036) (lf 8255348851) (lf 8255348851))) (node (node (lf 11610988677) (lf 3449251) (lf 93469628776486) (lf 11610988677)) (node (lf 11068532865973856059404) (lf 9298023783451228373008) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 138003542139091) (lf 95665565368366) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 1098959680723648520) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 85767544397852) (lf 134152364916786) (lf 10537312403)) (node (lf 30239992635415) (lf 102262634922008) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315693637) (lf 113257751429198) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 1044943972181000200) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084564) (lf 1135007172595253302) (lf 8707755013380910923826) (lf 990879889489084564)) (node (lf 11658900736126696652828) (lf 9298023790048298139676) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 16040943787) (lf 828743701672427540) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 1044912086343712780) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271621) (lf 3440987) (lf 7453232293481722200100) (lf 13745036271621)) (node (lf 57727112241189) (lf 6420169578360718196752) (lf 9002956974950468698186) (lf 57727112241189)) (node (lf 1695823) (lf 7600896322462261133356) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1098986074036666436) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 3506559) (lf 8707664934791293583398) (lf 13892706443)) (node (lf 11142328850567594852366) (lf 783712100156669976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12839492372788973043740) (lf 8855301946572114755638) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245805) (lf 828753594659684360) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84626873552489231146975240) (lf 864783498371137576) (lf 14764703804) (lf 84626873552489231146975240)) (node (lf 9076653868811560468630) (lf 138546787287064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 1135039055815114838) (lf 1892455) (lf 1892455)) (node (lf 3440907) (lf 666609714691473420) (lf 3440907) (lf 3440907))) (node (node (lf 1319067) (lf 927848738507571264) (lf 8117450199120411656248) (lf 1319067)) (node (lf 106115624272032) (lf 1134992876326813724) (lf 106115624272032) (lf 106115624272032)) (node (lf 13429788193594314358828) (lf 990896932388569124) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359031) (lf 6125057704176870785044) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 8117306064141126238228) (lf 90117)) (node (lf 1269903) (lf 107215269314624) (lf 8117477220718175928376) (lf 1269903)) (node (lf 565315) (lf 7600833269868454576168) (lf 565315) (lf 565315)) (node (lf 16175177957) (lf 12819185706) (lf 16175177957) (lf 16175177957))) (node (node (lf 9740061028098481635332) (lf 3293533) (lf 765702100633337892) (lf 9740061028098481635332)) (node (lf 57728185999397) (lf 8043483056850111528976) (lf 1098999263142838352) (lf 57728185999397)) (node (lf 113813078204559) (lf 7600923344060025405484) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 990900776048754758) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 878287698908119056) (lf 891803990382575654) (lf 1187857)) (node (lf 855780147877691534) (lf 85767544340504) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832853149) (lf 1080963973643927606) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653533) (lf 1044926379994693640) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428900450345582600) (lf 1134999476013858856) (lf 111063828348996) (lf 10330428900450345582600)) (node (lf 31339772715033) (lf 1135026961187029016) (lf 31339772715033) (lf 31339772715033)) (node (lf 6912794663) (lf 105014366601224) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 6272631652368769122316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3473729) (lf 107762072190996) (lf 1335431)) (node (lf 1319057) (lf 113262784872526) (lf 1044943972181000252) (lf 1319057)) (node (lf 1630279) (lf 819747499211669544) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 13154902084) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3309929) (lf 828752495416639524) (lf 11476770955)) (node (lf 25841543503883) (lf 6715389541134645952528) (lf 25841543503883) (lf 25841543503883)) (node (lf 102158438020455122562727954) (lf 8855419034664868462636) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 135805928259766) (lf 1062970465587028060) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1204243) (lf 94568939094040) (lf 101166478721066) (lf 1204243)) (node (lf 16308920467) (lf 819749693805658136) (lf 16308920467) (lf 16308920467)) (node (lf 876647) (lf 1135009369000935482) (lf 876647) (lf 876647)) (node (lf 909407) (lf 909824986230177800) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 1135014320024813612) (lf 127556905664586) (lf 14698373275)) (node (lf 33539064487963) (lf 7600833263271384809500) (lf 33539064487963) (lf 33539064487963)) (node (lf 66528037642281) (lf 115455096930312) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473689) (lf 107761535320076) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 882786895388966932) (lf 2483200005)) (node (lf 11611218085) (lf 138551552344150) (lf 1099008059235991612) (lf 11611218085)) (node (lf 12175256455500754599946) (lf 927833890268758056) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242064) (lf 15838576735) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887652997285959254020) (lf 3539313) (lf 8707745998485074772004) (lf 9887652997285959254020)) (node (lf 1417261) (lf 819734305072136208) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879364) (lf 864786791604420654) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389615675) (lf 765693303332175880) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 756694358065217564) (lf 8117450191423830261802) (lf 7748434236364146507923)) (node (lf 101167016476820) (lf 1135002771930857496) (lf 101167016476820) (lf 101167016476820)) (node (lf 1925283) (lf 1135012667535835200) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 129749620326408) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663780156267462668) (lf 837769597188259894) (lf 134155988795496) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 7600896313666168111132) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 909804096918732812) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 8707664920497642422284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 990873288056635412) (lf 4764917767)) (node (lf 100617059360903) (lf 837748699420622864) (lf 8707809066472044118084) (lf 100617059360903)) (node (lf 15906463885) (lf 783720898799976492) (lf 15906463885) (lf 15906463885)) (node (lf 7718199347) (lf 909834883244310596) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 3219847) (lf 101166210285606) (lf 3154255887)) (node (lf 130303739076749) (lf 1134986279256752144) (lf 130303739076749) (lf 130303739076749)) (node (lf 1126020867820241050) (lf 1135002771931185198) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727732019261) (lf 882795691481792520) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691192343) (lf 107212853395484) (lf 12348686392) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 981890277923356696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906709733) (lf 8053768276) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 120952453726216) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 102265520816186) (lf 8707809056576439468082) (lf 270359)) (node (lf 1581247) (lf 9298086840443081441308) (lf 1581247) (lf 1581247)) (node (lf 1941613) (lf 1062930883168428052) (lf 1941613) (lf 1941613)) (node (lf 3391789) (lf 8117450174931155845132) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 90119) (lf 3440955) (lf 7748380189865518874644) (lf 90119)) (node (lf 855771900466610318) (lf 1080971125838446656) (lf 1098979471933440056) (lf 855771900466610318)) (node (lf 1614019) (lf 774711502937882664) (lf 1614019) (lf 1614019)) (node (lf 15906676909) (lf 891817740988891178) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 3195235) (lf 11006345252) (lf 1006739467)) (node (lf 101716168335525) (lf 6346436645261274316816) (lf 9003056058540317540434) (lf 101716168335525)) (node (lf 130855776862350) (lf 8855301941074556616748) (lf 130855776862350) (lf 130855776862350)) (node (lf 13724936103172250566740) (lf 1062960575552520266) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 18143082815497) (lf 837759150552727568) (lf 1062940778772791334) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 783718697226534936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16980353181) (lf 1135007169977696310) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975708) (lf 12348489736) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107144219) (lf 864785697394393132) (lf 127556503011396) (lf 6107144219)) (node (lf 66524816023593) (lf 6346436651858344083484) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638257863) (lf 778248) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 7231862344203410636812) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3178821) (lf 115458653700116) (lf 1597579)) (node (lf 352291) (lf 119859854393428) (lf 1062960569982206012) (lf 352291)) (node (lf 12027736546106338197510) (lf 8855274917277769089064) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943791) (lf 13557555274) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 3244397) (lf 8117396144929766834212) (lf 11476885643)) (node (lf 96218878664843) (lf 774698308798349328) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970752647314) (lf 1135001672419835948) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122617) (lf 9395339272) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5570256915) (lf 102265520603160) (lf 11409162282) (lf 5570256915)) (node (lf 133603213598867) (lf 1080958476085461016) (lf 133603213598867) (lf 133603213598867)) (node (lf 106994141370981130044981282) (lf 927847081992372288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 891813885987192840) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025429) (lf 95663149137955) (lf 14764703824) (lf 33537051025429)) (node (lf 67623924883483) (lf 774704905868115996) (lf 67623924883483) (lf 67623924883483)) (node (lf 13282196222757368004648) (lf 129749620613128) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375389) (lf 115458116829196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 7748515297854340235284) (lf 11074117765)) (node (lf 15369347237) (lf 1135026963804553306) (lf 7748542345840383574084) (lf 15369347237)) (node (lf 14698537163) (lf 92367030485032) (lf 14698537163) (lf 14698537163)) (node (lf 1153054011731837160) (lf 882810542673657912) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537246859) (lf 3277173) (lf 990882084149657636) (lf 10537246859)) (node (lf 33538124898317) (lf 9297996761853464100880) (lf 33538124898317) (lf 33538124898317)) (node (lf 1794139) (lf 864786794020339758) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 891794094777597960) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190542357) (lf 878297595318222876) (lf 11945869362) (lf 46731190542357)) (node (lf 134152365310100) (lf 100061195714584) (lf 134152365310100) (lf 134152365310100)) (node (lf 8929278100447367282850) (lf 1135012667536113728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105597) (lf 945863679390810120) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230797) (lf 100066497577014) (lf 97861904072754) (lf 121506572230797)) (node (lf 68723570860061) (lf 837755300651417628) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255266859) (lf 1062954524816015372) (lf 8255266859) (lf 8255266859)) (node (lf 3309861) (lf 8560117989505461846028) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 9002956945263654748180) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 79170608758800) (lf 9003002007648207601732) (lf 8486322024707362447522)) (node (lf 15906611341) (lf 6863008545114027376684) (lf 15906611341) (lf 15906611341)) (node (lf 16443662515) (lf 945863686705791044) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 3441021) (lf 111061815083046) (lf 5301723143)) (node (lf 129753983303820) (lf 981863891657768976) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725718605909) (lf 9298239972726016966702) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 945846087204503560) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 89620667629596) (lf 129754720993336) (lf 12282159251)) (node (lf 100617327796375) (lf 113255335444504) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443613413) (lf 1135026961187029076) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 1098993765584617480) (lf 3178761) (lf 3178761))) (node (node (lf 221199) (lf 981886984287633466) (lf 882806686598266936) (lf 221199)) (node (lf 1581121) (lf 1134992876326518812) (lf 1581121) (lf 1581121)) (node (lf 62129722662957) (lf 860288694903832612) (lf 62129722662957) (lf 62129722662957)) (node (lf 3457327) (lf 8117477196528920117260) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244349) (lf 7453250299084138692628) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 107215269593152) (lf 107757508788284) (lf 4362346525)) (node (lf 1613893) (lf 783718699910938664) (lf 1613893) (lf 1613893)) (node (lf 7584211051) (lf 1062954526829281322) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885804043) (lf 3342691) (lf 11006509092) (lf 2885804043)) (node (lf 101166412513444) (lf 7084306408210998558736) (lf 101166412513444) (lf 101166412513444)) (node (lf 184723389923344) (lf 9298086849239174463532) (lf 184723389923344) (lf 184723389923344)) (node (lf 2023543) (lf 129755190755408) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728588) (lf 107212048072720) (lf 7748515307749944885286) (lf 10035389081661512728588)) (node (lf 11289920815357227327522) (lf 927833887449874456) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2105565) (lf 864793388674187322) (lf 2105565) (lf 2105565)) (node (lf 1056891) (lf 13556596744) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 94568939438124) (lf 115462009143366) (lf 10537361555)) (node (lf 11511308765289750265880) (lf 7084306414808068325404) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16577781959) (lf 107764957872136) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 6789149493632830849036) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3293509) (lf 134150351650836) (lf 1089541)) (node (lf 1400995) (lf 13087211604) (lf 129749620490300) (lf 1400995)) (node (lf 1035941177349128326) (lf 864783493069537320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8855513644349823500462) (lf 778320) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1155085) (lf 3211631) (lf 945846087204700196) (lf 1155085)) (node (lf 102816082649227) (lf 783705505637187600) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 7084387489496965791790) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515448) (lf 882782497342062600) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403094675) (lf 13086916632) (lf 134151828045866) (lf 10403094675)) (node (lf 16443187379) (lf 837765192095219736) (lf 16443187379) (lf 16443187379)) (node (lf 1876163) (lf 105558888316992) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 990893079265738760) (lf 2056383) (lf 2056383))) (node (node (lf 33537050976269) (lf 981880387217866798) (lf 120960372670546) (lf 33537050976269)) (node (lf 138001260109995) (lf 783712102841171996) (lf 138001260109995) (lf 138001260109995)) (node (lf 132506789404841) (lf 860280996711710732) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490077) (lf 134149814779916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 9002893894868871446548) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 1135039060579942512) (lf 9002920942854914785348) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 1134999473396301864) (lf 14698504331) (lf 14698504331)) (node (lf 140753663525096) (lf 108858027065404) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537279629) (lf 3375481) (lf 8707908128071660404772) (lf 10537279629)) (node (lf 59927477723173) (lf 8043645186436697161744) (lf 59927477723173) (lf 59927477723173)) (node (lf 104576584825608357357961242) (lf 95663283666990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 990873288056143880) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981044251920580612) (lf 864780749122306076) (lf 120958225186866) (lf 10182981044251920580612)) (node (lf 31339772796951) (lf 1135007169977434136) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047258181) (lf 113257751412814) (lf 7047258181) (lf 7047258181)) (node (lf 2105537) (lf 1098986069003108360) (lf 2105537) (lf 2105537))) (node (node (lf 121506572181645) (lf 1080963977066709046) (lf 8117450195821876772914) (lf 121506572181645)) (node (lf 68723570745373) (lf 864776896133988380) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726091) (lf 860280997248581652) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 909804095509331980) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271623) (lf 3539287) (lf 6789149506826970382372) (lf 13745036271623)) (node (lf 1384489) (lf 1134986279256260624) (lf 8707908146763358076998) (lf 1384489)) (node (lf 129757137682572) (lf 819749698234925100) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846315699) (lf 1044942872669577284) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 3383707) (lf 129753513033766) (lf 11745239183)) (node (lf 25841409253391) (lf 1134986279257047056) (lf 25841409253391) (lf 25841409253391)) (node (lf 1567320846287716436) (lf 7600923349557583544374) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852675792889672121417788) (lf 765703198936973320) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759301641) (lf 774711505823563816) (lf 13556596796) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 5772050456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443547813) (lf 1080983764853276758) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 1099008059235991560) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 1135009371618508858) (lf 1062950674377441336) (lf 778263)) (node (lf 96718788228421268288241696) (lf 8855419025868775440412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429734148749317144620) (lf 909817291058266148) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277107) (lf 9002956940865608237068) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 8560054943508725055508) (lf 1335429)) (node (lf 10805813393) (lf 113262784577614) (lf 1062957271447273532) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 6863008542915004121128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960527) (lf 12348809272) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033517067) (lf 3178857) (lf 129753378816036) (lf 5033517067)) (node (lf 127555698237606) (lf 8855193839290336739344) (lf 127555698237606) (lf 127555698237606)) (node (lf 50033618231379) (lf 94566053740588) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 1062964973599031378) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731948684) (lf 1134996725959720976) (lf 7748542329347709157414) (lf 9731948684)) (node (lf 12282388627) (lf 1080956277062172696) (lf 12282388627) (lf 12282388627)) (node (lf 843877) (lf 9298086856935755857978) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 15570108424) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 107213927415852) (lf 134153707094086) (lf 12550627475)) (node (lf 12953526441) (lf 8855193845887406506012) (lf 12953526441) (lf 12953526441)) (node (lf 1908841) (lf 111063492804616) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 765688906493804556) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 7231952420594004721684) (lf 4630585349)) (node (lf 10773348923201055662114) (lf 119859854393430) (lf 1044956066809086012) (lf 10773348923201055662114)) (node (lf 1908933) (lf 864783495485456424) (lf 1908933) (lf 1908933)) (node (lf 70926084186217) (lf 14764728412) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 1098968476816998436) (lf 80999653353768227677749252)) (node (lf 8633913991695816810658) (lf 9297942718657935556624) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045637) (lf 8855274920576303972398) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 990868890009567240) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 131952334995480) (lf 990885382684377130) (lf 14161207443)) (node (lf 12416491669) (lf 95663283355672) (lf 12416491669) (lf 12416491669)) (node (lf 1892547) (lf 1135012667535818816) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 108856349261832) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 95665565057059) (lf 127558113624156) (lf 85835946946058649289785356)) (node (lf 1126004372998078618) (lf 7084369465202851627036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16175145129) (lf 882782499154460684) (lf 16175145129) (lf 16175145129)) (node (lf 3440927) (lf 7453286323483111211020) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 7748542319452104507412) (lf 2617319431)) (node (lf 127005338443943) (lf 756683904919994384) (lf 1062957271447371844) (lf 127005338443943)) (node (lf 15906463941) (lf 9298239969427482083368) (lf 15906463941) (lf 15906463941)) (node (lf 7852679251) (lf 129755190755388) (lf 7852679251) (lf 7852679251))) (node (node (lf 11611119757) (lf 3473785) (lf 765703200144965670) (lf 11611119757)) (node (lf 11068532865973856010252) (lf 79170609250320) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121510733373595) (lf 1135002771931168814) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 747687700647411720) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 89620667334684) (lf 12348522552) (lf 10537312389)) (node (lf 65424633258023) (lf 1135009369000722456) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693605) (lf 1135020364117229646) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 945866977925742600) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084556) (lf 864793393975787578) (lf 909824986633027634) (lf 990879889489084556)) (node (lf 532543) (lf 927827290783072284) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 882810540257738772) (lf 16846250187) (lf 16846250187)) (node (lf 3260715) (lf 1062926485121630220) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 8560036937906308562980) (lf 22541666230281)) (node (lf 31338833174537) (lf 6862891436130552741904) (lf 9003002010946742485066) (lf 31338833174537)) (node (lf 44535523139655) (lf 837764094328520748) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867123) (lf 909835989198389318) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 3539327) (lf 828753594928267302) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 819740897712504856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810651) (lf 864791192066850870) (lf 1810651) (lf 1810651)) (node (lf 139105067245789) (lf 91263491948552) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330320810210796666888) (lf 878307491728326696) (lf 15570108476) (lf 10330320810210796666888)) (node (lf 1515577) (lf 119852807929880) (lf 1515577) (lf 1515577)) (node (lf 7449944167) (lf 1135039055815180400) (lf 7449944167) (lf 7449944167)) (node (lf 3457291) (lf 7231790286609372577804) (lf 3457291) (lf 3457291))) (node (node (lf 1319063) (lf 105564055699520) (lf 8560172056890246201400) (lf 1319063)) (node (lf 140750441922744) (lf 6420241649148895789096) (lf 140750441922744) (lf 140750441922744)) (node (lf 139104396091627) (lf 990882084351082532) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 90169885884436) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3326265) (lf 9002749779680795328532) (lf 155653)) (node (lf 1564827) (lf 981890282822516800) (lf 945857082321141816) (lf 1564827)) (node (lf 581699) (lf 774711500521963560) (lf 581699) (lf 581699)) (node (lf 16980517101) (lf 11409285162) (lf 16980517101) (lf 16980517101))) (node (node (lf 9740061028098951421958) (lf 3318163) (lf 765702101975515172) (lf 9740061028098951421958)) (node (lf 57727112224777) (lf 8855139796094808195088) (lf 1062977062656868432) (lf 57727112224777)) (node (lf 130855776895174) (lf 864785692092792876) (lf 130855776895174) (lf 130855776895174)) (node (lf 13724936103172250681444) (lf 1062958376529264710) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9346855575561) (lf 756694357259911184) (lf 909818389160493094) (lf 9346855575561)) (node (lf 1071961176664260774) (lf 85769960259608) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2072797) (lf 100063611879478) (lf 2072797) (lf 2072797)) (node (lf 139104664527069) (lf 11408850952) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 783720904101576748) (lf 13153992772) (lf 1269787)) (node (lf 66524279136297) (lf 131949449314328) (lf 66524279136297) (lf 66524279136297)) (node (lf 108203214782563847118569510) (lf 90166329114632) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326221) (lf 90169349013516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3506497) (lf 108861583835156) (lf 1597575)) (node (lf 1581217) (lf 1135020366734786638) (lf 1062958370958917692) (lf 1581217)) (node (lf 56630687948871) (lf 9297978760649094119464) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194319) (lf 13154115652) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 3342697) (lf 7231952429390097743908) (lf 13624254603)) (node (lf 58827026554891) (lf 6862963493724590800912) (lf 58827026554891) (lf 58827026554891)) (node (lf 133055538421954) (lf 9298140892434703007788) (lf 133055538421954) (lf 133055538421954)) (node (lf 66528440393833) (lf 1062977068226936936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1812111379) (lf 107213926793240) (lf 11408998442) (lf 1812111379)) (node (lf 102816619585683) (lf 837764092583575576) (lf 102816619585683) (lf 102816619585683)) (node (lf 942183) (lf 981886979388653626) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 990889780730806280) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 837765199141748782) (lf 129755928952906) (lf 8043618171440365453450)) (node (lf 67624059232307) (lf 774704903452196892) (lf 67624059232307) (lf 67624059232307)) (node (lf 13282196226605860044900) (lf 120952453586952) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490073) (lf 108861046964236) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 81369229656084) (lf 4630683653)) (node (lf 11342749829) (lf 1080983768276009050) (lf 8560181070686570725444) (lf 11342749829)) (node (lf 12175328513094792527882) (lf 92364748783656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323209296) (lf 16376127604) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9887652997286160605188) (lf 3178869) (lf 9002893903664964468772) (lf 9887652997286160605188)) (node (lf 33538124898341) (lf 9297978747454954586128) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308438262509879316) (lf 864786791738638382) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255332411) (lf 9932275720) (lf 8255332411) (lf 8255332411))) (node (node (lf 1220629) (lf 878294296783290396) (lf 8560172049193664806954) (lf 1220629)) (node (lf 134152768077988) (lf 837769590141796376) (lf 134152768077988) (lf 134152768077988)) (node (lf 1990851) (lf 981890279936835648) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 134148203708424) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736230924) (lf 864791194952532022) (lf 134156257230956) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 837755298235498524) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 76972189941772) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 828739301277106188) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 1062930883168305172) (lf 4765048839)) (node (lf 127005875364007) (lf 864770297587499024) (lf 9002956971651933814852) (lf 127005875364007)) (node (lf 15906611397) (lf 783720898934194220) (lf 15906611397) (lf 15906611397)) (node (lf 16577896691) (lf 107757508788287) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 3375485) (lf 11140562982) (lf 5301739535)) (node (lf 95119165653132) (lf 1080943082923016208) (lf 95119165653132) (lf 95119165653132)) (node (lf 1126020867820175514) (lf 8855419035764380090414) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727329366109) (lf 891802890870751240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838675991) (lf 981874339434151964) (lf 115461069619256) (lf 5838675991)) (node (lf 101717107957927) (lf 1080969471201902616) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443580645) (lf 138546787303508) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 127550328799240) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 107214866645050) (lf 8560280139982768406578) (lf 270351)) (node (lf 1564859) (lf 85767679016988) (lf 1564859) (lf 1564859)) (node (lf 68727060930667) (lf 860280998322323492) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457325) (lf 8560172032700990390284) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 9002758786880050085908) (lf 155655)) (node (lf 1318945) (lf 105561169854499) (lf 9002956965054864048184) (lf 1318945)) (node (lf 1630403) (lf 9297933724652820332584) (lf 1630403) (lf 1630403)) (node (lf 16980484269) (lf 909820589593149482) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812045835) (lf 3228003) (lf 107763145932836) (lf 1812045835)) (node (lf 128104447402149) (lf 6420223621556246741008) (lf 8707908158857985982556) (lf 128104447402149)) (node (lf 1071970524325265550) (lf 864785694508711980) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980549875) (lf 1062960569982378058) (lf 16980549875) (lf 16980549875))) (node (node (lf 44531361882121) (lf 864780748316999696) (lf 1098969576328626214) (lf 44531361882121)) (node (lf 1466419) (lf 819747494782369816) (lf 1466419) (lf 1466419)) (node (lf 778331) (lf 1080963974181027894) (lf 778331) (lf 778331)) (node (lf 1153060609606910172) (lf 491528) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6107127819) (lf 878307491996762156) (lf 129755526299716) (lf 6107127819)) (node (lf 66524816023577) (lf 6420223628153316507676) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257831) (lf 105015306240008) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 738667310071709708) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3195205) (lf 120956211920916) (lf 1335443)) (node (lf 417827) (lf 131948912214051) (lf 115454224498748) (lf 417827)) (node (lf 12027736550504384708614) (lf 837761897721184296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911055) (lf 13556768842) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 3260781) (lf 8560118002699601379364) (lf 13624369291)) (node (lf 129204361732267) (lf 9297933711458680799248) (lf 129204361732267) (lf 129204361732267)) (node (lf 1089990970752647314) (lf 7084369475098456277038) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077753) (lf 801717702841434120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 107214866432024) (lf 120957688315946) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 94566053412888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 927847082126590016) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 909828284765110280) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 95668451049518) (lf 15570108496) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 6862972507520915324956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196226605860044840) (lf 666609717040283660) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391773) (lf 120955675049996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 8117450179329202356244) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 1135026965952036954) (lf 8117477227315245695044) (lf 8412490009117514285188)) (node (lf 15772278987) (lf 1134999473396285480) (lf 15772278987) (lf 15772278987)) (node (lf 132507124990184) (lf 945860937456959544) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11610988683) (lf 3309941) (lf 8117513238520078680100) (lf 11610988683)) (node (lf 59927477723179) (lf 7600923328666862616592) (lf 59927477723179) (lf 59927477723179)) (node (lf 51133398278219) (lf 9298023799943902789678) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 909808493555515400) (lf 16980599019) (lf 16980599019))) (node (node (lf 46730922074117) (lf 819744752848519196) (lf 107764085456946) (lf 46730922074117)) (node (lf 134152767963284) (lf 981884780365135896) (lf 134152767963284) (lf 134152767963284)) (node (lf 1876069) (lf 113255469711438) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 990899676335603720) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521223348365) (lf 107214598225974) (lf 1062947375842558002) (lf 88521223348365)) (node (lf 35738221912093) (lf 9297996768450533867548) (lf 35738221912093) (lf 35738221912093)) (node (lf 7181262891) (lf 1062926485121916940) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 8707691942095406694412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 8560280123490093989908) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 981863889643962384) (lf 8707908145663846449220) (lf 8486285992611741450374)) (node (lf 129757137682628) (lf 7084369473998944649260) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577880275) (lf 990899682979577924) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 3506557) (lf 11140726822) (lf 5301985295)) (node (lf 1062944631225090188) (lf 9298140877041540218896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133398294557) (lf 1135002771931463726) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 990882084149297160) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 107212853674012) (lf 134152767569976) (lf 12282159239)) (node (lf 135801968418983) (lf 113255469662232) (lf 135801968418983) (lf 135801968418983)) (node (lf 15906676933) (lf 131949449314388) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 1044956066809085960) (lf 3211529) (lf 3211529))) (node (node (lf 516123) (lf 981891933633462330) (lf 891813885987225656) (lf 516123)) (node (lf 35738222010401) (lf 981870486714236956) (lf 35738222010401) (lf 35738222010401)) (node (lf 68727060930605) (lf 105014366797860) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506479) (lf 9002920912068589207564) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 765693305882492948) (lf 1106053)) (node (lf 2214797329) (lf 1135012670153392192) (lf 945863679390810172) (lf 2214797329)) (node (lf 1459221260487139394) (lf 8043564134837543878696) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7584211047) (lf 12819251250) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033287691) (lf 3424615) (lf 115459727441956) (lf 5033287691)) (node (lf 1044936279962468516) (lf 7600815242275805528080) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1513271052884099088) (lf 94563772039212) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147479) (lf 129749620613200) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035389081661512728584) (lf 89619862044688) (lf 8117450189224807006246) (lf 10035389081661512728584)) (node (lf 11289920813158002606098) (lf 92364614205464) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1810593) (lf 8855301948771138011194) (lf 1810593) (lf 1810593)) (node (lf 1056887) (lf 655368) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 981879287706239020) (lf 120959567364166) (lf 10537361547)) (node (lf 11511308769138242289688) (lf 756690504942682140) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16577781927) (lf 107758515421192) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 7231871351402665394188) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3342661) (lf 7231925398996240449556) (lf 872488965)) (node (lf 1466531) (lf 138546787287075) (lf 134148203872316) (lf 1466531)) (node (lf 1630405) (lf 864783493203755048) (lf 1630405) (lf 1630405)) (node (lf 1974385) (lf 14094426194) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559947) (lf 3285391) (lf 990882084149493796) (lf 15944059559947)) (node (lf 129205167055019) (lf 8043564121643404345360) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 837765193840148526) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872496543863466164280) (lf 891789696731021320) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013707411) (lf 10939449368) (lf 828755793951522858) (lf 12013707411)) (node (lf 12013838485) (lf 864786790262095896) (lf 12013838485) (lf 12013838485)) (node (lf 1876131) (lf 981890277923520576) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 1044936275599491080) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 1080959575597105187) (lf 127557442535506) (lf 51129237020685)) (node (lf 138001260044443) (lf 8855220867485170778140) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257833) (lf 12818939916) (lf 15638257833) (lf 15638257833)) (node (lf 3522845) (lf 801717703512834060) (lf 3522845) (lf 3522845)))) (node (node (node (lf 882795696851353733) (lf 3211601) (lf 7748524305053594992660) (lf 882795696851353733)) (node (lf 88859811120682653817520134) (lf 138549404860536) (lf 945863679390908484) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 8855419032465845207080) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 6375997500) (lf 1990771) (lf 1990771))) (node (node (lf 11611021453) (lf 3408249) (lf 9003056033251550101540) (lf 11611021453)) (node (lf 59926403915789) (lf 8855301925681393827856) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357895706) (lf 981880382318870574) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 1044916484389896200) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046450943836164) (lf 878307490923020316) (lf 127555295051826) (lf 10182981046450943836164)) (node (lf 65424767508531) (lf 864793387331960856) (lf 65424767508531) (lf 65424767508531)) (node (lf 7047258149) (lf 1135020364117213262) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 909835981346619400) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 100066497855542) (lf 8560172053591711318066) (lf 720662262378037388)) (node (lf 11658900736126696767532) (lf 8855301932278463594524) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15906726059) (lf 12819005460) (lf 15906726059) (lf 15906726059)) (node (lf 3457321) (lf 76971183144972) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541129293831) (lf 3359067) (lf 747687702123823140) (lf 22541129293831)) (node (lf 31338833174565) (lf 6198808649475800924176) (lf 1044946171204337738) (lf 31338833174565)) (node (lf 1062970471896088716) (lf 9297978762848117375020) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16309182643) (lf 1062957277017636932) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 3408255) (lf 134151559610406) (lf 13892722831)) (node (lf 61026049810471) (lf 756690501989793816) (lf 61026049810471) (lf 61026049810471)) (node (lf 1567303803656110108) (lf 864791189650931766) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 114852565098911132447113276) (lf 11140382728) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18143619751945) (lf 819747502097350696) (lf 655420) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 131948912214040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369543845) (lf 119854821228630) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 6051198665889813790732) (lf 3326217) (lf 3326217))) (node (node (lf 778255) (lf 1135014320964337722) (lf 882806687403638840) (lf 778255)) (node (lf 11806492703664705601568) (lf 1080949680529866780) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314407980) (lf 945860936114782244) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309875) (lf 8560280119092047478796) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 97866467393556) (lf 1597573)) (node (lf 12953329821) (lf 113260637110350) (lf 1098986069003108412) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 7084369471799921393704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449731119) (lf 516156) (lf 7449731119) (lf 7449731119))) (node (node (lf 80396297311661228071944203) (lf 3211625) (lf 134151425392676) (lf 80396297311661228071944203)) (node (lf 127555698237604) (lf 756683910288834576) (lf 127555698237604) (lf 127555698237604)) (node (lf 47834460741651) (lf 1135001672419541036) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986667575) (lf 1062964968028889170) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970662170764) (lf 1135014318145765392) (lf 8707773021182350671910) (lf 87970662170764)) (node (lf 16308953267) (lf 92367030124568) (lf 16308953267) (lf 16308953267)) (node (lf 876645) (lf 102260353433658) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 15838576648) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 1135001672419213347) (lf 13556645962) (lf 14698111123)) (node (lf 105565532897448) (lf 756690507358601244) (lf 105565532897448) (lf 105565532897448)) (node (lf 66528037642343) (lf 111057050353672) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 97865930522636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 7748461254658811691028) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 131952334995542) (lf 1062970465587003452) (lf 88255274378863047984037892)) (node (lf 15570878660) (lf 9298023796645367906344) (lf 15570878660) (lf 15570878660)) (node (lf 62129722695761) (lf 15570821224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887580933094851559428) (lf 3457393) (lf 7748515306650433257508) (lf 9887580933094851559428)) (node (lf 8633859947400709554314) (lf 7084369458605781860368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995510293) (lf 837765196256067630) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615731) (lf 1044912086343319560) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 13087211544) (lf 1062942977796046890) (lf 12013756563)) (node (lf 16443187365) (lf 981880382318559256) (lf 16443187365) (lf 16443187365)) (node (lf 1892515) (lf 981890277923536960) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 5369200648) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 95665565229102) (lf 129757136912476) (lf 85837127537679366701088780)) (node (lf 1126004372998013082) (lf 819740902141902876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1080992019110461608) (lf 891817738975625228) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473695) (lf 801717704855011340) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 8560199058696801173524) (lf 4764803079)) (node (lf 100616656707719) (lf 774698303697911824) (lf 1098986069003206724) (lf 100616656707719)) (node (lf 13624713357) (lf 1134999473396580392) (lf 13624713357) (lf 13624713357)) (node (lf 7852679219) (lf 129749620613180) (lf 7852679219) (lf 7852679219))) (node (node (lf 6346382602072256233604) (lf 3506553) (lf 7453250308979743342630) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 981863889644453904) (lf 95119232770189) (lf 95119232770189)) (node (lf 138003542139035) (lf 981880382318886958) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 11006148616) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 85767544659996) (lf 107764488110136) (lf 85771907383428)) (node (lf 65424633258007) (lf 927847081589604376) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852564549) (lf 1135020364117508174) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 990902974870536200) (lf 3227907) (lf 3227907))) (node (node (lf 990878240020267148) (lf 878307492936286266) (lf 8560199075189475590194) (lf 990878240020267148)) (node (lf 516155) (lf 927827290917290012) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 891794096455729172) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 1098955282677465100) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79790579942186610048679940) (lf 3539291) (lf 8707610890496253411364) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 7084252365015470014480) (lf 8707908148962381332554) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 8855274919476792344620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306159701) (lf 909835982755938374) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892706439) (lf 107215269134371) (lf 8560118003799113007142) (lf 13892706439)) (node (lf 96218744414351) (lf 837755296490422296) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353243) (lf 9298023804341949300790) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180253) (lf 882796790993436680) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345598996) (lf 981877088682983464) (lf 15838576700) (lf 10330428900450345598996)) (node (lf 35737953558569) (lf 8053768216) (lf 35737953558569) (lf 35737953558569)) (node (lf 7986815079) (lf 105012755791880) (lf 7986815079) (lf 7986815079)) (node (lf 3178765) (lf 666609716033650700) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 107215269298240) (lf 8707746009480191049784) (lf 1319055)) (node (lf 140750441922720) (lf 6715389554328785485864) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175177963) (lf 1062954526426628132) (lf 16175177963) (lf 16175177963)) (node (lf 3473719) (lf 7231862348601457147924) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 91269397528596) (lf 286725)) (node (lf 1237135) (lf 981891934036115520) (lf 990893079265935416) (lf 1237135)) (node (lf 614467) (lf 774711500656181288) (lf 614467) (lf 614467)) (node (lf 16175177901) (lf 860288695306485802) (lf 16175177901) (lf 16175177901))) (node (node (lf 9740061028098951421956) (lf 3514795) (lf 97867541135396) (lf 9740061028098951421956)) (node (lf 57728185999369) (lf 702640714760290320) (lf 8560280157574954451026) (lf 57728185999369)) (node (lf 113813011087502) (lf 864785692227010604) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724918087124272316500) (lf 945866978798223434) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 44531361898509) (lf 774708755769425936) (lf 990883183661121574) (lf 44531361898509)) (node (lf 1071961176664260750) (lf 1134992876326060056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810589) (lf 1135007169977679926) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131228) (lf 882798990016725000) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1946378251) (lf 819749701120606252) (lf 115461874925636) (lf 1946378251)) (node (lf 66524279136281) (lf 1135039055815114776) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040927463) (lf 105014769303560) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 6789140486433576091660) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1204363) (lf 3522881) (lf 111060607123476) (lf 1204363)) (node (lf 303139) (lf 1135020368882270286) (lf 111056043720764) (lf 303139)) (node (lf 12027736550504854511682) (lf 7084387486198430908456) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194287) (lf 13289119814) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 3178861) (lf 828752496758816804) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 7084324422609508073488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119860928987282) (lf 1080958476622889004) (lf 119860928987282) (lf 119860928987282)) (node (lf 66528440393785) (lf 666609712007053320) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3422724115) (lf 95668450738200) (lf 107763548586026) (lf 3422724115)) (node (lf 133603213631667) (lf 864785690750451736) (lf 133603213631667) (lf 133603213631667)) (node (lf 942187) (lf 9298239979323086733370) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 1062947375842476040) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 864786796906020910) (lf 134153975529546) (lf 1286173)) (node (lf 32439015923739) (lf 774704903586414620) (lf 32439015923739) (lf 32439015923739)) (node (lf 108807751488355205487820840) (lf 120952655151112) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522841) (lf 111060070252556) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 1062930883168141332) (lf 4630814725)) (node (lf 15369314469) (lf 119857707155546) (lf 9002902928456405270596) (lf 15369314469)) (node (lf 12175328519691862294538) (lf 981877083783987240) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507192107241) (lf 16375513183) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321394720907) (lf 3195253) (lf 909817290051633188) (lf 86321394720907)) (node (lf 24741897609229) (lf 7084387473004291375120) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 8043645202929371578414) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266875) (lf 828743699054886920) (lf 8255266875) (lf 8255266875))) (node (node (lf 15944596496403) (lf 774708756574732316) (lf 8707746001783609655338) (lf 15944596496403)) (node (lf 134152768077972) (lf 864791188308672536) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990819) (lf 1080969471739166784) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 909834881834975240) (lf 8657969217) (lf 8657969217))) (node (node (lf 86322065875085) (lf 878307492667850806) (lf 7231952437086679138354) (lf 86322065875085)) (node (lf 33539064438813) (lf 837755298369716252) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449960523) (lf 945832893937762316) (lf 7449960523) (lf 7449960523)) (node (lf 3227941) (lf 7231952416195958210572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 1098959680724140052) (lf 11208351879)) (node (lf 127005875298439) (lf 927820693310210064) (lf 8560280149878373056580) (lf 127005875298439)) (node (lf 14832672909) (lf 783720901215895596) (lf 14832672909) (lf 14832672909)) (node (lf 16846332147) (lf 107764957970500) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723147) (lf 3391869) (lf 107763280150566) (lf 5301723147)) (node (lf 129753983303844) (lf 79172890968080) (lf 129753983303844) (lf 129753983303844)) (node (lf 1126020317460381850) (lf 981880384332185646) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68727329366077) (lf 909817289648668680) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691175943) (lf 981891931620196380) (lf 120958627840056) (lf 3691175943)) (node (lf 101717107859607) (lf 105561169854488) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638241477) (lf 1080983764853276756) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 990907372917112840) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 102265520832570) (lf 8707854092572713254962) (lf 778273)) (node (lf 1564855) (lf 1080949679992766492) (lf 1564855) (lf 1564855)) (node (lf 62129722712109) (lf 12819136548) (lf 62129722712109) (lf 62129722712109)) (node (lf 3359023) (lf 8707745985290935238668) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 93468420816916) (lf 155659)) (node (lf 2214830105) (lf 105564055994432) (lf 9003002001051137835064) (lf 2214830105)) (node (lf 1663171) (lf 7600842277067709333544) (lf 1663171) (lf 1663171)) (node (lf 9298240007368016167084) (lf 945860936517435434) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2885787659) (lf 3260771) (lf 108862657576996) (lf 2885787659)) (node (lf 128105521160359) (lf 6715371526736136437776) (lf 9003056064037875679324) (lf 128105521160359)) (node (lf 62127843434513) (lf 9298023798844391161900) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549861) (lf 120952655151184) (lf 16980549861) (lf 16980549861))) (node (node (lf 44532435656713) (lf 878307490117713936) (lf 7305793449980110340134) (lf 44532435656713)) (node (lf 63225878470707) (lf 837761893560287256) (lf 63225878470707) (lf 63225878470707)) (node (lf 778327) (lf 9298239977124063477814) (lf 778327) (lf 778327)) (node (lf 1139548161054703836) (lf 13153894408) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6107389979) (lf 94568939421740) (lf 134153572876356) (lf 6107389979)) (node (lf 66524279021593) (lf 6715371533333206204444) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911047) (lf 105015708942344) (lf 16040911047) (lf 16040911047)) (node (lf 3424531) (lf 8560027917512914272268) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1597587) (lf 3227973) (lf 127553281785876) (lf 1597587)) (node (lf 1351843) (lf 131948912214083) (lf 120952453726268) (lf 1351843)) (node (lf 15503843527) (lf 9297996775047603634216) (lf 15503843527) (lf 15503843527)) (node (lf 16040911023) (lf 655423) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 3309933) (lf 882795691481989156) (lf 13624500363)) (node (lf 102815948431499) (lf 6862972500923845558288) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 819750795330633774) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515496) (lf 828739301008310280) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 82814444134824463330082835) (lf 105564055535640) (lf 127554758180906) (lf 82814444134824463330082835)) (node (lf 12416606373) (lf 1135001672419213336) (lf 12416606373) (lf 12416606373)) (node (lf 1925349) (lf 927847084408291392) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 101160438923272) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477269) (lf 95663149309998) (lf 15838576720) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 7084333436405832597532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196226605860028456) (lf 860277698176778252) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440925) (lf 127552744914956) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 8560172037099036901396) (lf 11074183301)) (node (lf 1368103) (lf 131952335061104) (lf 8560199085085080240196) (lf 1368103)) (node (lf 13893197963) (lf 1080956277062549544) (lf 13893197963) (lf 13893197963)) (node (lf 140753663541484) (lf 1062950674377728056) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940485) (lf 3342709) (lf 9002956954059747770404) (lf 9731940485)) (node (lf 59926403964941) (lf 864770298930003984) (lf 59926403964941) (lf 59926403964941)) (node (lf 67626072694859) (lf 927837186387722286) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 81369229328392) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182728842672787832836) (lf 878301993364799516) (lf 11946033202) (lf 10182728842672787832836)) (node (lf 1499191) (lf 1080963973643681816) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 981897974504915022) (lf 7315726437) (lf 7315726437)) (node (lf 2105585) (lf 1044942872669356040) (lf 2105585) (lf 2105585))) (node (node (lf 121506840682645) (lf 981884785264377910) (lf 882803388868755506) (lf 121506840682645)) (node (lf 68723839311917) (lf 7600923335263932383260) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040960235) (lf 860277698713649172) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 882782497342455820) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 9003001981259928535060) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 1080943082922508304) (lf 9003056050843736145988) (lf 8486322021408760414342)) (node (lf 120959836651660) (lf 819749695819005996) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577880243) (lf 990899676537126980) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 3539325) (lf 120957419880486) (lf 9731956875)) (node (lf 129753983254668) (lf 1080943083460100112) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725718605853) (lf 7084387493895012302902) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 1044925280483049480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100065692762246) (lf 1134996726765027356) (lf 13153894460) (lf 100065692762246)) (node (lf 135801968320663) (lf 113257751363608) (lf 135801968320663) (lf 135801968320663)) (node (lf 15906676901) (lf 1135039055815114836) (lf 15906676901) (lf 15906676901)) (node (lf 3227913) (lf 1098999263142838280) (lf 3227913) (lf 3227913))) (node (node (lf 778267) (lf 1080966176089964602) (lf 909828284765143096) (lf 778267)) (node (lf 11806208975238779568160) (lf 85769960734748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788193594314408036) (lf 882810541331480612) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162419) (lf 990868890010124300) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3309885) (lf 7748398204264028389396) (lf 1138821)) (node (lf 4362346521) (lf 1135014321366990912) (lf 990899676335603772) (lf 4362346521)) (node (lf 1459212463387459588) (lf 783718702192640040) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7584211023) (lf 12348547128) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3506535) (lf 120957285662756) (lf 2885902347)) (node (lf 127554691580068) (lf 756683907872915472) (lf 127554691580068) (lf 127554691580068)) (node (lf 184725470322704) (lf 981879282807242796) (lf 184725470322704) (lf 184725470322704)) (node (lf 8121147447) (lf 990907379560972370) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170764) (lf 981874338628845584) (lf 8707745999584586399782) (lf 87970662170764)) (node (lf 11289920815357025861650) (lf 92364748423192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2105505) (lf 864793391090106426) (lf 2105505) (lf 2105505)) (node (lf 1056879) (lf 14093533192) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 1080958479508570156) (lf 127556637229126) (lf 12550643867)) (node (lf 12953526455) (lf 756690505076899868) (lf 12953526455) (lf 12953526455)) (node (lf 15503777959) (lf 108864469516296) (lf 15503777959) (lf 15503777959)) (node (lf 3227925) (lf 93467883945996) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 7453286327881157722132) (lf 1409359877)) (node (lf 1351717) (lf 138546787287107) (lf 990907372917112892) (lf 1351717)) (node (lf 15637995717) (lf 8043645199630836695080) (lf 15637995717) (lf 15637995717)) (node (lf 62129856946281) (lf 14093639762) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957921293) (lf 3375473) (lf 1044925280483246116) (lf 24740957921293)) (node (lf 129205167022219) (lf 8855220860888101011472) (lf 129205167022219) (lf 129205167022219)) (node (lf 46734814781461) (lf 837765193974366254) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 909804095508938760) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161191059) (lf 13086933016) (lf 8707691958588081111082) (lf 14161191059)) (node (lf 16443138213) (lf 927837185984806936) (lf 16443138213) (lf 16443138213)) (node (lf 1925351) (lf 1080969471202066496) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 1062950674377408520) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 1080959579020197934) (lf 129756465823826) (lf 51131384569877)) (node (lf 855786745484361882) (lf 783712105122873372) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16175145189) (lf 9396019212) (lf 16175145189) (lf 16175145189)) (node (lf 3359007) (lf 7231925394598193938444) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 9002902902068126203924) (lf 1006706695)) (node (lf 100617059377319) (lf 138551552344184) (lf 990899676335702084) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 981877085797302312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986913395) (lf 115461539381308) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537246853) (lf 3424633) (lf 9003074047650059616292) (lf 10537246853)) (node (lf 59927477723149) (lf 864770301345923088) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510733439179) (lf 1080959575597416494) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 1062930883167813640) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046451145187332) (lf 927831143905607708) (lf 129754318340146) (lf 10182981046451145187332)) (node (lf 65424767508519) (lf 102260219002904) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852630117) (lf 981897974504931406) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 990900775847247880) (lf 3187075) (lf 3187075))) (node (node (lf 8117288054694580748428) (lf 107214598504502) (lf 8707746006181656166450) (lf 8117288054694580748428)) (node (lf 11658900734477227884572) (lf 864776898415689756) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16040943819) (lf 801722103908155412) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 990868890009960460) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666164743) (lf 3391835) (lf 7231871364596804927524) (lf 22541666164743)) (node (lf 22542605918217) (lf 6346382602065745772560) (lf 8117513259410799607882) (lf 22542605918217)) (node (lf 129757137633420) (lf 7084387488397454164012) (lf 129757137633420) (lf 129757137633420)) (node (lf 9224480056519836713138) (lf 1062957271447494724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 3441023) (lf 7453286337776762372134) (lf 11745222795)) (node (lf 61026049777679) (lf 774704900767711256) (lf 61026049777679) (lf 61026049777679)) (node (lf 1567320846287716380) (lf 8043645207327418089526) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792886373586534460) (lf 801731996492808200) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759285257) (lf 837761900606865448) (lf 14093533244) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 8053751832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003074085041038983332) (lf 1135026961187029078) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391755) (lf 81373255860236) (lf 3391755) (lf 3391755))) (node (node (lf 86441664369572614215221262) (lf 927847087293972544) (lf 7748515317645549535288) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 9298239962830412316700) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788191944845590572) (lf 945846088077295652) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326259) (lf 8707854071681992327180) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 101165002326036) (lf 1138823)) (node (lf 1319069) (lf 981897979403911246) (lf 909835981346619452) (lf 1319069)) (node (lf 1876165) (lf 819747496795750440) (lf 1876165) (lf 1876165)) (node (lf 110620845065368920025317422) (lf 1564732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9597722763) (lf 3228009) (lf 6789203550022498926628) (lf 9597722763)) (node (lf 1400875) (lf 9297915697060171284496) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 1080958476085805100) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 1098993770618060882) (lf 16577880247) (lf 16577880247))) (node (node (lf 10738606222) (lf 89620666875928) (lf 9002956955159259398182) (lf 10738606222)) (node (lf 12550824083) (lf 1134999473395925016) (lf 12550824083) (lf 12550824083)) (node (lf 942181) (lf 1080966172667183162) (lf 942181) (lf 942181)) (node (lf 974959) (lf 16375513096) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 1135001675037114412) (lf 115462277578826) (lf 12550627467)) (node (lf 1531963) (lf 9297915703657241051164) (lf 1531963) (lf 1531963)) (node (lf 66527500754985) (lf 12818448392) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375385) (lf 101164465455116) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 8117396136133673811988) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 13087211606) (lf 1098999263142838332) (lf 10773348921001831055364)) (node (lf 1663051) (lf 927833887852838952) (lf 1663051) (lf 1663051)) (node (lf 70926084186193) (lf 15570108511) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 8117450188125295378468) (lf 9887652990688889487364)) (node (lf 8633913990596238000266) (lf 819734302656217104) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045589) (lf 9297996778346138517550) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615723) (lf 1098955282677071880) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 138549404860440) (lf 7453367404769078444074) (lf 14161240211)) (node (lf 16443187349) (lf 1080959575597105176) (lf 16443187349) (lf 16443187349)) (node (lf 1990891) (lf 1080969471202082880) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 120952453562376) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 1135002774548742190) (lf 134155183489116) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 9297978754052024352796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 891789698409218060) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 8117369110137863028748) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3162451) (lf 9002920916466635718676) (lf 2617368583)) (node (lf 127005875314855) (lf 783705503086870544) (lf 8117513256112264724548) (lf 127005875314855)) (node (lf 15906611403) (lf 6862972516317008347180) (lf 15906611403) (lf 15906611403)) (node (lf 8255332435) (lf 891820491177246788) (lf 8255332435) (lf 8255332435))) (node (node (lf 1171471) (lf 3539321) (lf 8707628905994274553894) (lf 1171471)) (node (lf 130303739125925) (lf 1080943082922999824) (lf 130303739125925) (lf 130303739125925)) (node (lf 1126020867820241098) (lf 1080959575597432878) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072701) (lf 828752495148040200) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 107212853379100) (lf 108863999754296) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 105558753935384) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852564517) (lf 119852807929940) (lf 7852564517) (lf 7852564517)) (node (lf 3260675) (lf 1044946171204288520) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489035404) (lf 927843788759089210) (lf 8707773027779420438578) (lf 990879889489035404)) (node (lf 516151) (lf 8043708243428550230044) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 909808494965243924) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 882782498147827724) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9739988966106397196292) (lf 3244381) (lf 9002758795676143108132) (lf 9739988966106397196292)) (node (lf 57727112241161) (lf 702640712344371216) (lf 1098993765584617552) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 837764096744439852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329415253) (lf 108864469598278) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892968591) (lf 89619861536784) (lf 8707691956389057855526) (lf 13892968591)) (node (lf 131403384971431) (lf 864776894657298456) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853149) (lf 927841586850152502) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719085) (lf 891803990382395400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428896601853558792) (lf 981891932425502760) (lf 16375513148) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 138546787303448) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274567) (lf 76972189384712) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 7748299120674179547148) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 105558888153123) (lf 9002893914660080746552) (lf 1564833)) (node (lf 1153027620231119008) (lf 6862963506918730334248) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980484331) (lf 12819152934) (lf 16980484331) (lf 16980484331)) (node (lf 3506487) (lf 738671708118220820) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p36767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9684e84c121194f8e08f806704d91e8646c87a08f731ee40fb53e182aa4f7e9b8841a90e3221c43847fb91b21fea9eed16b0dce45b29edc6270c954f6603d8f0aa7af1a1c9eac41b27a720cc466500d824e4462804d00920194f463cd88cca79f01bc2cb8432a79b03ec07b80308837100c20d5113a05a45e4805c1b31f5912a620884a8a013402480584c12225402625c84b520114f2e1f480f325a94f26296824ca78f08bc2c6934d002a09ba9e2c189037d4f0e25c925e8f6b20a43da53c1837e0b5c0de53bf831e1b2424d84d2a77b1b441dc539da73a42f47fe84b3217d4eee31186210a95235e46c88d6968f2d1c9dd8b1107022c329ddc38d070e30725a3c38f070a0e2c5a353b98b1a16f29b7c57526dd4ede090882aa23f41bc93584b725114466201804502a64dc420d4c23878630b2254c67509512d466118b5098ff31fc5eb8bcb07822eaa806d00d223e12dc88c53b5a31e40cc25b91b8895305042544b5987862d629d3c40f0bbe152a63fd3a7191a0f0c63f53b380960b8c1264cfb8a76009413743bb87ca0eea3efc81b0fbd308e67d838906fe308a67dcc3b070633ea5a8cb51163a0df45b353b1826e12aa9d7c32d00620acc9d6c19f07794eae2ca85910e714ea615483b8862b08b418a53a7878e0f3468b53a597d234841e18d38a7470b5c7c253a1882204dc254539f8da20eea9ced39d200212bc801539d897a12dc866539b882212a29ccc57f00ba16ac041939791461dce4428772a72b466c8d3847b2361491e923925308f649729c9c2310b1a09aa9c8c0e305f50ef61f283bca71f065c0ed538d8bbe02bc15f430987d20c229c5c3e3043a0fe29c4cf971f420b347d853878aa616aa9c2c305270718bc315854a882f100c20b53818456023c153537f8aa6106a9becf0b021a3e7a9bdc73f0de11f7620385cd0fba4dd29bcc04108394dde1f286670cd60ee29bac22b01360a9a20ec559083920ce44288328f3722143cd5373880606d4975932126e320d43cec81b0f394dbe029824c9edf3d9c7b784b51e994db629b85390db94ab62cb92ac83bf0f8c3a981dea6d71d4c28c53698ea608941fe53678c320f8407182f89173239c47488b8a6cb18642f68642a6c71d041f9536184420ff29afc4030ab21062988c55700724c429aec08f260d4b162ab92c4a6b74b243e1535982421e4a3f7c2232665048647087ee823704840fe811aa6af03d408c5355a6aa157c2ad9270a6ab430c2ab90c4a6a7423413b90e6895b0504256436187be0d829a8c03b083201fc9a7c76d10594d362b4824ca69700ec20c5349881a01a407f8432a68f0d94956534580624ac41948374a68715a49a0c2dd267f012c126533d903a1f9e47987e6a67707fc1048118a6733fec13b90068f5b23a43d653378d9a1b2c2a5533584424cce079811ea663424c87682771e294cbe2eb8632849b08bc126426d846209b2956c23125590ffe1f183fea65b15942de532b83161352388c0ff0e214ca61ef82510c320bec0f88362a64f012495c8030a64b1b240c783aca6470f9436c86210e71077e11283fe83bb07740fc81dea60314ac98085f6a64313040938154a63f155411f531d815614f429d85370582066c018531b84ee4c6611e931781024c563e2876d91c61db2989c6270c9d4c46113930f85a60902986c8ab0f8d4c2e43488f30f3d4c26142823ca60f00d408680bea60b1d5c41553038c7a15fc2f9852b2603229c4708888a5ff1b9425f8688a5db089c01f92eca5fb18f497dc5c30be54be611382c504814bde373851ca5eb03740e381cd04154bce20c85f725e320bc455c8d111554bbe37386888ec31d844658688a5db0b5412048439086238441552eb8aba0114260841ca5d319243238738a5cf12e40948154a5cb157c12052e382aa4b863e48799916a1e6296fc1b501894b760b2869503021adc96dc7a5110e237296cc6250c9d4b5e0fe81fb06121cd41bb52d58c4e0c22969c3df02c61a5c1b186b725a31fe447988d28ca71b3c27145f9814603722fac58d051e0d9c035826e8a3b17e428e85f48c9b19343958652a59f170c2fb52cda0660cdc80e52bf8db20ee295ec5230b514ae6099813104151f4e3f788e111891d962bf876525851c463188488860f0fa4183470f8e1e1c9c38840098012000c95e47698ed21f4a41fc885107d1f5e95c87d6906f238442147578eae20da003c007000a4afa965c83711c2226a964c8e10fad1d9641f85ab0eca228a963c83910894b1637385f6900b1da440248658ec22192961c00900024b062bf842a913b16ac3adc75b11394afe1d0865d062d1fce3b087f290731d6c41c52bd8b861112431c84711a2218a3eec44510921f7295dc8432573238445352b78e7e19123e8c8e30fa10c0e1f4830290931d9442452b58e861aca3e7c8e10f9d4ace3f887d991a21f623c4c8bf0f114ac60b6816b00610ff61f183fca55f193c2b18650a55b01bc13752ab88961222954c80711e623921fac3db07e94a9e7cb82d522614a967c2909b25470b3c84052a183f608040ed529f83fa080c0ed423d844e08f294ec72d0e4e065c1dd529ba2fa18f48bd5299a2ae18f48aa52978e5a3dd6033806b04153a9e94b8ea7006a00e47ba4ea7a52e3b0401f8ea6a52f00dc01e80431d514a5616b82cd1f2d4a4e16682d32101) (ReplayFast.packedGroup 6 0x7e40fe945ca903098c1928030a6c31d449b0545983125162a3fc193032a00c2a2cc3cb28b151f63c487a8a8f722dc32154798e521cbc38654778f0a22c2a3ac74b0da21c32a39c2a1224951c636a83bb0cdf19bc39c546f8ea20ff2a36c61d05f151ae2d594698eb61f12424c72b06111ede42487b6a8cf010406154658db20ef2a31c6cf09fa1c32a30c3d10e820fd2a12c2a90e4e1cac1de82032849517e282870ca8bb509439883bca8b70624a2cc6c3075d515e3a78518a8ab175415d54538e9e4e42a28c741289f0fd4a26c6f32897225c40f45098e961422a24c507043e4daaa23c75b1151511621f847ca8871d2c28293f4a8830c0c184862b057d4fc6282874b27e150fe849943d8ac250ee0239439882a08fca1bc7cd106950d69f98180a8674ac41bb54318db6139a9fcc61727f150be071942d87ea4ffc08954298daa50a2a15c0f1023d50a60cd832b077d509e079942585520c1aa11c5bb0c99508622b847091df1bcc3dac7b511dd507e07a811ea83b063c36483aea837063c26a54198b1a09b2a0bc1650301142610f85090a3150562828518a827066427254118c2e11f2a07c203023150360c584ef28171b0426a54098ab60b549769407a61a17da9f8c2250a3123ee36188fb0c320a8445b87e7100e4fc417c540581a604729c8c21f272121f60d186db09c91e9e0a581be82f705ec3d3887ca807084ca00c74707e94ffe3c58824a7fb03cc18353fb81e64fa29fcc0e508f94aae07a92aaa7ef2264322468ba7a61a2a461c82711854fd61118518a7e71e9441253f183d60eba9f7c18b0d824fb624d84d2a7d713ec25253e98c4e0c1a9f3c631060d4f5e30e82faa79f1304762535d822a4d7432253bf90ca20c29d7c6c109a54ea613f9098a747034c0eb53918a0e14623efc7df0f754e16219843ca6ff1d8c3db53738ac616f29b2c1f711214d8e089864326bb1e3446153518c4a122a9a5c55d27ad4d162b193b8a657039408a5321a11a157484e531f896a408a98dc60726254bfe3138304a5f302cc08d52f58de2155c37952f3846a4eba972c04925e94b7e1f39344a5af100c97952d387d24e12960c40326a12d4601c931a91f71cfc9b248f9807a4b7a47bc55725fd23d61c392d291e714349df48f180764dfa3eec09b0fb923a616993a291cf0f849c848e387d24ea2470cb4716a123661ed9362883b100c20e48d188064d2a465c04526e522fe167935c917b143499548b583fe4b5a459c4052581221e02192e4910b157c97c487b844e4c7a414c04526410c4611683108473089c11c43f787b60fda17cc3e105f10a9e11582a68893101c2244427880a109a216c40508590d8e1ef836284ab08a412a42538452094a17dc3e105f51116203844486bf0f7c1af423f844e08fa11dc227047509061138240862f08b418b4313845a0c4a1f9c3db07e50fc61ed83f087df0f6c1f744198806106220ac403082910a620284288857101421544a18812128226ac50d09a911f6288847c8f2320a43c848279052209a400c82910011e9e41487a68f1b20a43c641f7910e07da097c887025d1ece44387b2909f221c427481b910e21ea3c5c8870f151e9644387a48027206c0094819903620623e6c81b0f991e1640d87848eeb206c3ba47f790361fda3b1c8850ec5220e442888290b7221442d4783910a1e0a3b3c8bf0ecd226645f88bc909b22fc42647eb917e1faa3f2c8bf0fc91f5645f87d491172364445477991b21de2436c8d910d91dde4748776912f23a4473487791d221da433c8e910cd202647488088fc723a43f1488d91e622323bdc8f30ef521d6479887490d323cc434484b91e6212a403c8f3100d1fe647987f8912b22d44654881916a220240ac8b51029200e45a8802832323440c8487f91a221fa42bc8d110ad211e468884690272344409477f91a21dfa30fc8e30c3d215647188548f7b23843de475591c21d5242fc8e110bd1c9647d8724912723d4392489191f21c92447c8f70e49223647887248c3f22cc30f458591321612445c8950b09222644b85848a57223c29547c1911a14aa3dfc88b0a551ef6444852a8f77224c29547b7912214aa0fbc7bf03ed1ea63de81f68f231f040fb478f8f7607da3bdc7b703ed06463d48190825f1e4409747798f1e04ba04ec77901391dde3bb809c8ecf1dec04e40138ece004a3b1c76300251d7e3af80128ebb1d7400947598eb2004a3aac75500254c3e1138557261d0eb61ee83ac875f0f741d744d38a1a134a263c50f098d132628784c888ff144423f4443880e110a223c407088d110620384408947102425153c7851a4f1a9dec3e527794e9e11993a6a73f0f949cf53b188224ec29a3c597268d4dd62e69374895b19d425652eb88064baa976c55b25d94c961ee9324a5ab0fa496a52bf87ca4afa182c3e906090c2e1f4830a857308cc15c42bd84660af215dc2330575115e207845686e70f9c1b9437787ce0dda1bcc3e706f1129620884a4877f0f941df43b987ca0ee21dbc3e5076d09be118826e84d708c41354271846209c215fc233057d129e20884a684d308c4134437187ce0dc21bac3e706e90cb611a832c858308cc1604433881a10ca255c41109550fee1f183fa87f30f8c1fc52ab8c4a4aaa9d9c40d279d4e362b793b299f708cc9c645498a9233ea2fac2310be9)) (q (ReplayFast.packedGroup 6 0x16a431e8e30ab2f15fc2d453c9a8ee4b3a6c8c1172bc6575c71e8e2308b609cc6c88db51bfe563c6c4959901021dac3ab8e271c6238ac23d88b29b2337fcac78d8900ba389a08bd5e3022e379a6c6d2c70889045e08b83e507d237fc1f3826b0a6e09a400f82c11c05045eaf295e71bfe4f2416183e907ce0f94135853704d2007c16095972b1e08240ff811705d657ac6cb8d931b1a364422d95e8abd70f940ff82051c46385470f8db508ca0e840ed8e392b3206e453d55e79bfe4f24acb95d70e6e1cb4171864b2bcd57a61d08d9f1b3611ec3ee55e79c2a388c233872d0e661c341f28e311c82387c71c863d07421bac69355e5abae38f2af1cdff08265786aeb958f0879577e6ff82c32b16388c7208e0308d20b1c6da55dd8cd24e6aaebc43b2bad576e3759588abb30f941f495d0abaf388caec856107ce37fc1f49393051a575c1399556abb30f9c6ff83e927260a346f355d7808e00ec6c155d582520f941f3956f065a19ac74f55d38076106c9a78080aba30bbc17285d50581573eaa9823c8fbf17343ef9374ab9b0a1c01d8835105a1dd43ad8083070e4e1aae5c387071a31b29e4c3e707d209a400a83e707d24f24135558b87ca0f9c1f482bb2b160ae2ae4c2df2ac5571e3b995b08f1f1fec3c7484d909a21baae2c34d068a0f941f395c3826a0cb2ae0c16529fa56fe96d817cab7b0df468255bb8ad656e63828690ab6f225434355b589ae1292ad9c4c1201956c602e8082aa53010c0bb82812a5156be33493a08b4f51a42d3559787ca0f9c1f4826904d60084acb55ad80ba05dc04155ab81460b02ad4c08f017d569e39983e50e6e0f9c1f482c32b4e14dc2f08271003e0ae2ad3c3e507d20b0c16482bb1c0556963e5883311a1568e1f283e92b43177c05782c0ab3f00e443d54ada95a16aaacec5c50f79566e2e68444ab33043471855978a720cb2430c75b10c151ae2aa946b10f54c5698a823cab2b144407681f6ab2729841c08a64ab231d5c459558f87ce0fa4ac6c59700de09c2ac5c537003e09c2ac4c55b04824c3496755878f861f2c3e388370f0622ac22280bf091e17caac2c561008e55eaac1d489037d55de0489576a90f521c12044278afe109aac0c09b0b9a111aabfc091260d55f6419841aaaf7554c12055798ffe1e940be55778f961e0c06155758f9255ce44a8684995b32b41c38b34aae319a434848f58e7a23d2ab7c3e507ce55b60a08675065917c645585f0aad7000c00282a725660c5a67ccd47070e33e2ab4c3e507d20f8c5aa8b3505422c9aab3c3e507d25542ab2cc8d06fe31caab1c3e507d25152ab0c38106fe557e0a993d10d0d5576a3b80c2aab7023c06155598efe1f1aaabd553047d555643d95538f9620cc20c555181460ae2aa7c57f2a9b0174216554b8086054c970823eaa9315fc9c35547912a1f22aa2c65d0d0d550e33493b0aa830f74361888caa7f1fe440e542d8e8e0864a16553d904e1c92a9dc047082a50dc11e5539846608c4182466f8ce619baa9bc6c30de552ce01893cd296554d60218238aa671d3c9fa5531860e0c24156825b0a9554be0fe8488815302a404f8470aa5b034c10d81daaa5700e4140855f2a53020ca93d315047d549602d803b01064d3c20b552383461b6c271552181de03c401854158e9650529ffd3ff07ed547e0c486c30759546e282951aaa3b08949b5551b8e965466306870caa2f1a841bc52978e564a5c18455158d3a05a41b1545b87a60a84a2d551382ca1a5426355118f9a1eeaa87c30d2a1b19e41a5550b85024262a84c561083523be1e588eeaa0f3c2c8b4828521115416958803106360dd2993c0a304664c9aa81c38702c61a5c1b155019f5e0b5484c54ff9f3e0b5484454fd8d2a1aca638c16302ca31c2a7dc13f0276082a9bdc6c109d64deaa7cc4ff0a31523e07e8625291d53de0cb83bca9eb1c9c36a86d9255e152aa79c0d3023553c631880ff091553be1638de6a9db035c0ad81dca9d7422c7d082c7224950761e082a1283953a6395870aa9cf032c227846ea9cb0ebc1fa94e39012207aa70c0a30fc95286a5084188fcb175415e47e18c320f0415082d90fc21f943f3882305f20794a00541b8d92506aa6fc2a107820b643f087e50fce208c17c871707e9537612182eea9b708649b387470fce20741fb547b911a51eaa6cc0fb04c60c22a3ed47d0225535e02d8254a98f18c4a6354d58606081c1bc54d38d821bcaa5dd4bb037d53460b58370a99f036c9c754cd90021c92a65d3cd06115326208840f09c1531e07f8308a98b1c4467d93e6a987114c0d084e4a97f112ca5f54c18f222142a5fc7270e5613941018488a9571ca439594aaa97b1ed40e054bb8f66203a477c1890d8623bc0e054b980b616049bf54b7809217e2a5ac04901b952ce1558306a963062c26954af84061392a56c75b0f7d52a612b830506061cd4a5447b788fe11f42bf87b7088d52ae12b83092953081c1bb54a785524f9e07f93e6a94b02fca51c785106952862d5949f8eb620b2a4ec21f28ad50d6a1a83f6a8e30f94a38549b889611baa4cc203023d525e3d0949590420fdaa49c431090d52460cc84ff03b5523e218848aa91b052c0de548b87ea0704a44c7b31049521ea1b841aa90b46bc1699092a6371d3c98d54838b3610f2a2ec465235d0ff6a1282a907fa) (q (ReplayFast.packedGroup 6 0x39e07380eb0ea9376e25a8ddaa7a34f44344560186ea0ddc18e825f0a9557fe2ae9118a8db03b4a3655fd8efe1dba9fbc7470c2e086424793f707ed57ee3a383f0a7ef4fdc41155f9a8961bc2afbc895114157d609b84a6abe71e740aa44ad882212b2af8c5d308dd57be36d81a3077957b61e883cb16a9513e3a086c1289d198633086c3062d57a6a4f85a8abcf53ec9cd540f83f2503aaf2c39f057d578e0328252abc31634a4355df85aa221aaebc5270945561e04885c32b0d57560aa95b98f321e02ad3c2d1048156960d992e6ab4751a411e558f9cae0c5aabec073017555ee08680c4aad7024405f556183ee20941fb5557881204ac0468754aa6b0244a9a55558afe017421555358b8611126c8c57f1b21542672f81b3119a1e6c973548b8b8a0b3c9c0548786ca09baa1cc58129ad4f562bf85aa8fa31f443ac53598d1e1c22977c0ad015e0ef274fc03f00723aca74dc2af033e0eda74bc12d062e395c120451f80860e8409382a70fb64b243f987c3062e147c1204e7b89ae4ec273cc0472a1139d618b882907961a22736c7451cd70fcc6fe86b29caf04843e14e51a8c21dec40e4e4da80e08fa725c21329151ebe0e086b711ae1eba6e5c12d1b95384e2b080470481383e2b08e07808e521a6e5c663094536ce6d98e1e9b7356544484db39bce381c6dc80470ac255ec16182c505a636ccab18dca9c0f379c7038e229c17003c18b4e07808e158470387cb106638262b080470831381e12082c3058a559c7014dff8b8a17da6fec82711bd37e69c388a3106610526fac3170fee1eea408c121102137c63a286b311be209c1fb4def8e8a0fda6f6c3d1190137962f182e69bb74f54344405f8452024c02f80129ba714bc6e7c53f0d2136f626684a29b53049c022815326b20c523b4c76910692c360bb8b0c9b27149418a4d87862a55f43fa42a39b26379c6c382a3066a36a4ab78e231baa38d470f8e5f1cf623326c3c3371c890a8e19b8e451c460a8c7204b3185ba559a151cda91b6a5724ab78335065e0a8c6e98e0f1c0e011426081291662054c0bb8d8696631e6441892ea8547386417184031baa38d402284c10cb604a46ea800904520f9c1f48d8900b605dc0a995690f2655843aa8b2305462cc26d7c177223136a66d4855d1c4536a66c9956f07ca0f9c6de8e450cd60cb419b8339024637d46e784b7008a15642a68521001208a433583371bda36bc6fe8da91bca376c3c984631be2026c3aa805b1b05376e0aa81b72b7237e26decdef066e39e26c9d56f001236f42a685610abe156c6dc8e6b1cf239d419983390cd636a47258e511bb6382413a804325de0b14a9a87cb0f36364c25995b91cd9364e0a981771b2536f67118e0b1b7a36d46ea8e3d008e55bc0048dff096e12f42608e9f1d2e159433583330d22393436f870504ea08fc72b8e9b0f8e0b4c45585f70b7e17147098e0e9bff37fc1f383e3073a011c1399438aaa7011caab52ef8246575273fc3cb19dd39ee41992ea80fb016c0bb807c9cbf12e432d92ee9c17382c7114e2787020e345984e1387ca0fa4ad54e0b86620ce4ab78dff1c8a12d471a4dff808e50e4004827504ee363a6e0c6ad0d0d36f67118047001209e4aaa4da987ca0fa42ea95aa9afb0b5411e4009aaa6002208bc091099a111a004c009022e36a46be80472bbd35f66d48d7d022e57942aa8e5f10f536a608b95e50aaa37fcac78d89007208f43e187cb0f8a1d5c3b9875b1c62389c6cbc57f00ba16a4040848f08550026aa98e7b087e045c6d4800905aa0b246e040098bc6554c73d8da90012568c08b95e50aaa37fcac7823d0f8a1d6c71892c71b2e1f143ad87cb0f06045caf285551bfe563c31e92c71b7a22fc7054da98bc60024ad181172bca155422e8da90592388c6c395a510f536a62f18009022e57942aa823d1b52384c6c94e7b822e57942aa8dff2b1e55ac73f8e7b0c7a170cad382c30592562c70555a78476564698685f2aad7045caf285551c624b1c45287cd0476178c08b95a71bfd364602e8d90aaa7579408b82851b114b1e2bf92c38c7a16a26dec1172bca15546ff958f2b2e36f2752c081272e16a26cdc57f00ba11ec3ab842a9afb104c08b8dff1d4a35f46cd4ea59bfe0b0cac58117058e380a733c79110e6544a72fc7cb106610647114e13abca37fcac78e5f0afe045c2aa828500ba08f43e187cb0f8a1d5c3b9875b085602042d4848f1ccd36a608b95e50aaa554a6cfc28510f5366e6ff82c32b16045c6d982c92bbd35f6234845d2b4e577a004c117007200fc02395e51bfe563c6c98d7d1b2e36a422e8d9f0012366a6c8c47b0855045e08b8d911c253a4e1d0956a9b23575c6ff958f2bca364422e843c9b2337fcac78e2b1c4e364408b8e31001311ec00492c725853a2e423889e9d0b226c2d44d91822e379c6c88e139b1200d46da4d918006575c6ff958f1b2211742348e931d163a94742847b258620ec42384450b9a384c16e958a9b2357846ff4117abc6364408b8e2308d2390208bcd91022e09ccaf195d71bfe563c71e8e271c46362422e805d2bce38c4715889b08f656426c8c1172bae3644af48e3cabd71db404055e9abd239026e0cdb32b463702af4c2732bd2228c3b995eb1b1236d402e9599010157ae6ff958f1c4d57a66ff82732b1e389caf3c57f0a9e) (ReplayFast.packedGroup 6 0xf4427888d9104220943d087b32d9d5cf60b186972de95cee40883d6ae7306243bd5737a67e046ab9ac37506e605b4136568587725a141dd5733833e0af241fd309107e553ab80c4f12e015cc6302864cae5f081c08f572d8932544ab95c14b2de95ca62e7860eae4f065cb92c31907755c8e118823506e55c862ec9630ad9f5b3c0be44c5aa261314433886aae3f550436183cb11ca1bc2b8ec50f27de1b0443b88928b0f161c2de46298c5a18a2b8dc32107755c6639e86830d6531d61bf8c74ae2f141c9fa52dba5b624dab88c3992e215c561cd81deae270964038571184ae572aaf5c0372bd61efab87c04902b9572e18e8372aacb572cab2570d88d6046ab85c235082219d42a548b584ae22d2b84c39b07f5249649189250a955c1e18e8374ad3b13ec26f46b9846608c4b4e46b58d721c5435a56ffadfe3332b82c6830de15c0e05382bcae031bc43dac7b5037d5bfe665868319855bf61278294adf704a497156f98b6e5bcab7bc14b03855bd6adf86b2ade7180c326416982d2131ab56d6ad288153361ef869d299a5452a02c21b28095bc618c834aaddf126c2634d0d871a0dfc68656eda6160602b75c319273d5ba61008378ace3058cb3847598eda1d62b73c4e509be06749cd56e58d2a1322b71c4fd09c95b862bf946aad570174b559596adbf1a5c1c386b6827b04f410556dda5b60602b6dc6e111195b660d1819b09555b5e023823eab9f011cae745f18be21f1aaf1c5832bc55b5610996d387a22362b68c877103d534e01f80c12ab208f2a5ec18b297a534aac7c03900b6549ea938080838b1974ac741c3838607840e241e3808608f20c1c6b911ba1e940bfc18303c605fab67c1e9037d5b362608e0ea6934ecc9a48302ad970e3c5b256c9963630e41bf8c20ad8f068c1df56c580de09b2b61d34f010d5ad603596b4ad8337f41f956bf80b65a9ab56c0f72d5954fe3a282172a7d5af61f9875d9bfa1ada0c8c1910eb95aee3b580808e0f1cc43958706ad731a5c0b1936481d7005407556b78d822232b5ac36704dd5ace01d92d6aa7f540ca9f83f2ad63326c1c68c84ad5f0e045914d878cba049c6c356ad81460c0a383c5050e0d5aae9cb808087ff08841ff56a9804e0372062c6970d6d03060628003018132061e18c80ad4f00ec04096a5a69e2342b51c19707755a86b0986b6ad3f235c45d569d81e60c0ab4dc2ff0c651d7e048875ead33086c0ea5697808a130432e934aad2b048418b569398b60f3c61c569182425a3e32e8127062d57a6af484188ed31da420c45a98b0216a2b46cc3d07a62e4ab45c32f07755a260939644ad0f30345c583d118015a1605582bca6b31cc43959358a90f14c42968365290e0084196475f845a1d7ab07c4b92c1d52862a994a09d2f198c74b4daf8aa636ba3efc4070fbd52cea9c94b2aa634e0ca9854f58e6253d2a40c23529014b7e2a292de9b8315446e0407d84f601f2961c54f25855a0e0208418aa13155ca84557b806a55eaa9dc5612a755406a8091c091f70f2447d542f843250bab2fc5872cbd35f601f8d7cad03010c11f4dbd896636f2aefc2272bbd569601e95a4a58f153c963567f8ab24b3a97ec54f25f956561f09594a52f03ec94b53ef89da4fbab3ec75107fd596e0b6965aa61300e4984543984fe50e274fc0471d3d547e1e5951eaa371b44a8d54f9843e53e2a30c21328c1524610f9490a6f3100c9bc48f1880623c29b5c22126d5221e1138886a6530e1434b9328a9c30b84a70507f81ea4d4283bd07720fe27cc1e1896ea0ff0f141e88950a0ef276c50a83cb12a53fe683f8ff9098241dab3dc55311a1381e2b084bd1c0d59e62ae841aaafb101c048957d0ea959dea2082b8aceb113c07c8486ace7161c2c48738ace31a5c1b0566f855257bab36c0a3013e0c1ab35c64d2cd311a408d56678332138ab32c7350e6219dc9dd566388ae11b2b30c5d708ad597e2e785630a95597628184aa80d301a4105565b84ba0ddaa85c2872a1559662c08252acaf002413b8d88acab03d41054937842e05f249ac935126e152ab29c2130432085c52c5651893613b483446298c52152aa5fc4fb089652fc28c81f903fa13943988488ac9f17b439f8642ac9b19ac348564b81460afa08ec223023959263688319077608041b85647980a01ec55456458cba0c526dec1291b794b8e02192e3047d590e1c18314ac8353f4aebc86911a5045e26695d7022d58feaaa883f907e1f2aad6c0372b5958f60138456ac7720ac20d563989721a1aaf2c121045a1ef418b85bf2bc958de022841b1056048409383152a064462aa3d547047d58d63b68794ac6720bc45585eeab3f0a14acf563181460af2b17c775108158b60528456ac5710f4aced3b30535527e115854f2b394e1ea4f9386ac530d941344b5180b62d42b13c12d062d589623d9610ac4711ec4539621906e54d2b0fc58100b609fc12953098aaa4c22b0ec5d5057d586e20484b511e15306a60847cac33108c21e475f880e372c096875eac2f17543075615850621ea6e5c4cd1b9557ce20b95f31069528e167955b29461072b09c8d7111d584603285830855583e32d93d125cd1d7e432875eac1b1d74423953480c301843aa560b8cba1a22b04c38f25b9581e29782beac0b1d8441852d78ab24b5ab01c0af0bbe115a075c01f01b9)))) (q (q (ReplayFast.packedGroup 6 0x6d40dc9020a86f1034a1b581f979e34441e58d30b03b2e4c61e83cb184d54261e28bf680fb00dc03e4e5f8aae397a9d6c03d2a110abe15793acad371764b4d50d38ac2434abf1c1d32fc542e62f190b8af0f0854bc356e38d9e5b8ac0dc74d2e115c1e34f9706ae231a7cb885671870e59c26bec55b1af9535636a94d4ad8b165cb62557d806a55f2a60c511298137d61168df4b0030e241c58b76a86f163c2a552a7a2d645747cf90890ab24a9ca1b92eca54f106470480411f0d4a9697884149f374a94c0092a7058e3ec27c1cf9b05ae0b341698f829f374a8c7c482c91f354a8e16a92a28fab1dfc3f847a38faa1e8ac0cd0931c1e4612c0bccfb08dd21fe43f882eaaa71584aa957eb89723f82800d0012fd64012800c4b509824002bf2c1b502aa4ed600780bc8d17157402284c10d154c7ebf2931f276942ce85984b5215d6056bf29020b02715bc12654e98e6253a2c08d811206612ec8115811897e12f48c7580f8f0a22c428e45918b2209aabfdd7fb2f61603660d83c3171d5ebebd797b0ad371644b4d580b9e1645a413f90e2b013155402e9526b00f3004605838117f960166008b09071a302ac01c5690b0d600695282c9254d5ffe8e097fd9e3a0a1484d57fb91865eaabfcd4012f5f230cbd7559b8136566abfbcba9191531ee6428ba5078631ea7b5c4bb095e3daabfac4bb26951a2e3458418a1ab157486a503da076410425a903cafe70e2c1c28c6ca15b0a0477a507b825212dc88c5073869a5eb41a24f03869a0d941a54ef98abe471276dd0731df23bbc76d827d1dbd3be677c828304ea3c0a77ccef91e6941ce839828704f60a0483d5073afe641cc13f90acafe70a1413b90fca1a715642a990d2afe315542ad856124d95fbe2c8826cafdb471426090309df309e477c532180764d2a906d3210abe15848c74ed99db2130425b920c9db347fc25c91f69d935fb47648ed1096a3b62bf6d7ed098212dc7b557ed9ea612e47a557eb896e433aac7c2772b1d5fa631e8f1cafc70124bbc53a9a7523c6cbf18edca7535fa49d49070afd30a1413b90f0afcf3c6c1418edcafcb4ed425c84c1230d5f8e14282791de95f8644a97df8cb61a22beed7dd1e823b8413c8efaafbb5f7485b827f20e95f7613b828522113ff685e8ffd09724312bedc49b02964182beccf1d1dba0b2478257d7a1c63c2c13b9088afab46bc164912aafa7168cbc957d1850a549abe7d12f22f60b1484c57cd8d1e5f329acc7310e561c249ac97cd8d1a4eeabddc3c32f755f2e1c08b48af930bfcbad55278072549ab61c8d100765b0abe3c55d2d4d5f1602e805b21d1501e16a9406a17315649aa4d9f9e86490485c921b007659eca1b8d9eaf7f424c16a8fa8a26344c4bdf57c38d1e15da949d12705924232898d29322620b1484d57c1a24a0b3c8be529585964a5489857bfa24a45f4164908aaacb559459357bd8e621cac38657bb8312392abcec22f048a00c2679c38719e55abeab296af16595cf61c3973c95f72becbce57938e8a5e4c1fb57b98e6e53eea7d84a6af4f085c1c6869526312ea6bd38ba907822f2257dc38d15f5275e150946c925324a44eb57b7a0d212d482657b588720a6abd9c5612d7d5ec63a383f6938f3ebc3568fb2925324a41c689c686bf1a5c1af57af8e8e190a98fd31f20555eb609a815ca91b083ca46569fad3e1902bd5c7470c815ea62258486af4f0f341e18c7caf4b1c6c1d7560187325c8cb005733a77a5ccc9cf57a3879a0f0c59257a181aa11c23dac6c303121ed2bcfc6c1031613bc26947b58f6a1bcabcecbbd06fe2c12bcdc0d502395e6615482e693af275c49e4bcbaf320f141e88bcaaf332fe41e18d28af2f29ec56c577d8e6e1764160977d014e082a1d6c1e907595e562828476af2737f435a579184665b7611782e480cb019412a54fd82ca5b74a7e578f86ca0a723d3c4f10f4d29ee53d8a7d07962b1a954d2a928b15e3627f9412af17090c14b4a7b878a0f4453d57899bfa53f2a2fc60d28bd5e1e10b820f14f95d560ae8342ab9f0c64baa83baab271a5c1c09318a8bf1cc4395945e95871584ae74abd9586564c1c6838715792b0e56b8a7106fe2b0abc2c1f90a314c5698a8082af0710c403856278cba589abc0c15903a92bee57f838115f52d165aa8381168924a64e383811251275e509837f13ad5dfe18c8e9a827b04e409e577d81565dc2bbdc74507e5346e1e18d1aaef304dc0ae57778b1e10cabbac7cf28715af607a8486a6331d14b5e531781e201c2686c03926312d3e5a7838116c933e66868cf8847300e498b8238aee7596ca8257718bb20b02bb7c0f102da01c2bb6c023003e005412e92b100e15dae6a48bd507963452bb4d65b25bd5cbe0fd972eaecf08cc11782e8aecb0b8c08d576381aa046abb0c5592d4d5d5e39b87310e565d5abafc0a1013e082abaec04d01b95d6e2ec82bcaeb302ac1055757a75609c2baac20106e95d4e013815ca93307e4a4c5749870e5d22ba8c38d2d9d4aa69549536ae9f126c262574d82be0de2ba5c4112a462932a20c871104903ee00f80fb288156feadf86b6ae931cf4107814b2e8f1a0cb9e57458e564e42ba1c04b0bf1535619096a2938f24c41c389c6a5a308cc118823529a9031696880c4ae8311a432646338a7214fc319573f83f61462b67c14b042e) (ReplayFast.packedGroup 6 0x36626eec50f1afe553c21a8dbe9bb337242498da69baf36dc6e8c49303ea36726e6d54f086a39f2249c5110925370e288850d0a1e592cb18887d0e22355a249c10d092536c62a88db105c60b846e18419105620dc6c28e049b87011c6f44db18aa236dc6d5c04103ea210c20c4da39b863a2474397e31bbd3616288850d013617342244d818f9a567a445c5230bdd2226288989309221ebe42a88448e47109c41d88570a221242250c02102b9027620f809c88530b4c962412f85ae4bda04ece251c8e14c42a6809d025e10a43d78045111212ec20a882b0e46217c25048898a6215347518de10b0a21544168415096a4e8474c47af885214c42a693bf08321c8e41688550b0a3a8c74e84bb094a1c76288850f08da112c6a645858a226232214c56f0a9a14442868585105620d44168757106e1f3442a8427092210a421f84430882000c044809b0a4e1c7439187798586384a391c54d277e38dc298852f094a21f415f8e110976554c2d1934a8e3b15bc6f445859c12105425d8dfa885338a42a6856f1c5a10a438e98770b0a37da38ec047277e38da214c5310a5a12949cd8021089610ca097c09d1c8e14c42a68511085204bc02093bf083220ac416883710aa07d4248863d0e3a15bc6fb95b51be51c7674e95b51d1904be723854d025e12d42c2c4a110ca20c420a412f9c8e0274214858508d6391c04e84290b0a14c4288812f25d620b442a84910c7a4fac74e412f8a62144409784910c7a3a749d08de2825f14c42a685110a1a214c42a8837105a10640018443025e11849d08e868b0b14c42a685111b6215bc6e6863d0922215441692eb082a12d4c534429813a166c11b8577085211ac6db44298a9a011c20c882b106e07d422f8e2c83eb1444286988e813b391c2988e3f0ac615a4c4d882b106a38ec41b87cd013a36ac6c29893008e62646ce8da309ae11849d88d7f2bbe360204ec82d10aa20ac41b85111c86624c2498491021a02746d884611be5027604e80752aa504be2308dde813b00ec41a87cd261e13a43ce854d0e4207bc0f38719013a221ca9495530bda01ec34587af31490276287882b0eae14442148103106e624c2a6803b277e20d43e687750a621de4445952b010609cc13b809d0cba62846e88e130586375cc5480a50146383204ec80b0a1e1d5c28884290f9a4c3c11381210806153439187210e3a07bc0f9809d1c260b242f383af0f7a628c2c2880106c5027628787570a2210a43e68837312615349df84031c26089c391872103de07cc0fa82c90bce02743de8755025e22223bcc1030ef2222e03d95528ef3143c3ab85110852089c41b98930a9a00ec9df87cd0eea100c29887230e4207bc0f9952b010609cc13b888b1c260b0c2f387bd0cba1de400980891ba262a46ebcdc71cf6370a6e8cddd1bb2375c9a38dd0b153074ca5a58a79b8e4e846d658a1906a1f34c5058a589820542c51c65d0625626e2a688d11b563614023935e9c7720c44408e3b1b56369c25d989a9c7714c42a6803b277e38ec25d84c11d324e846f04e3b906222047218e3b31371434c4d58a18592384ac4fc2732aa54efe25a841b277e1286286850f0cb61282c4ec511092661b420a58998a1a143c25a865b31321072c4dc6e509e562669df84a0b12f0434c405895813e029424458938a2214342e1844090bb02043ba885c884f14442878426b1230a0cb40588f8122110ac46c63d0921622e3ab954eb113198c18a450b8a1660aac43c74d07f5621616f87e4b107170c2235881806a0202ae6c58100b620acae687cf29ad582610a807b2c1161fe3a786250a3207f4245587d9eea09c2c3dd35b048161ce31392d530e60c12a5dc1892976516296ec07b25b961e600f80f704de4b52336c6710cda1ce285ec4b1217961de25d90cd896a4332801c4bb0982400ac3ad2cb2b2d61ce07b82beb0e31634137586f892e61b642b882eb0d7199c3328738af1308643a2978907ed61a610883d3016e0702c33c6c109d61bb2c32c21930c70f3c1fa586182b2056c9e6585f84320f041fa585d8776050c36d86d509494f5e07693d6a617052c0be930b098d616e30b848f0c854ffe10c93feb0b31a5435b53ffa7fe0452c2bc74f0ca161560b286950e8a0fdc41087a110da235c49b951309721acab72c1652dc94fce9f997b0b0a718741f0850d1042209440e886d2b2a223426884c6b0a31474a3b80c0810f0f447254085810e0004042487f897e4bac43f84f8b09f1574414865d27a161362e98456b097164c39c5849821a3ecac23d16722d61b948b6528b895e12ec945584584320fd2970c043047e4b840a7584384325e4ac20c4b323514e5634193949b9f15ac6e7860eb07f103c20585410a66183c236583d8cd21292c1dd185235612f481458398c322232c1bc683191d60d6c089189237e13048165833897a461ac18c52d0a6e183aa16c48f285960be8da918b096e40ba3aec75d07ed60b68c491b3096e40b2c15c60d0e1d60a610883d3016e52f21d6c5d10c1d0d86410881d0ff6201c1d68360b04f1cc4393864ab04b16c42db9336b047036c0ee54e5a53645d23f4c7310e4e193a0f0c3c105421d1c30c81e105f207940f594e483c31fa43f38809103a0ebc0f0940082af158425b81292a9505460ab800502a14746094812723a12e461e28b90b043)) (q (ReplayFast.packedGroup 6 0x5e6a856c2432f3140f62b7829c9db3196c094955e9d47157cad34ea1a24645241d0915a970b33e45c24e9d87be058c3c84e9984020eea746c741031613bc7254e8981ca50b2743c69f063a0de2741d36f087939f63a883fa9cef1b54b8d4e6b8d2a5ada731d83126e50ffe3a883fe9cc30e6c1fc4e578aa6574a729c59127261942727c2b91c8f029cbac4e4384ea09dc7854e3fa15a438a71dc7310e5638deb39932c89b3136425244f78ab613da716ced9207938a62d191b49c4b085ca4b4e11825a6222706c12d1cae6222702c21730a937f601f8e969bf711bcc2684769bef0e1c67a868319f937266e495649be715642a9855d252137a62a990d49bc70e2cb654de1970a0e246a344f7807e0b5427b4ddf8a6e14bc2de4ddd87d21d3c31387389bb30c6c1b84dd78e620eea3e8c74502ca4b6cc2c42538fa2094a6e8c03d0366030a6e6c55b2b2235f26e4c3eb2d5d371e1be825121c536dec108f77036e3e826d3c04f2699368e16f98129aef08ac04787549aeb56e40a94d73a94a23426acc55f2a8e5f7a6abc1290972353632d84a29a4b1554142930928d24f52684c199043e13fc0ec4cf789d623ca5f6c4ed29611c5638a87130936131c269871990ee21aa0fac3e90c5e1ce20f3d3bb0ca10276288809d03ea14342878d56813b07d404e86790e4214440f381f30e32143c27d951d1a9a34b46ac8b6d071a5cacb7a8bdd028a087c0cc81d896f713f432941a18a02530a0cec1a1033911563a4869083eb52fc0fa875308aa37345f646b184420fe222acbed0a1e07d43a7850d1ae61d4c69e86b10e96115404e867916f61a44199856b1c9d1ac604e86790e42079c38c863d0d612fb6286850f1ae911560fa809d0cf219ac22a874b0ea62dea5a6cbed071a0e045a64bed96c60e1c67b4b7b8e4214340f387190a1e35dc69e8d7516f637347354b7b8a1a143c1e883c517da4a7469244e78de2512cbbd4455813a19a40fa872b0e4e112c22a43f5a8960fd222ac48509ce12220fac455297e07d222acd090a1236dc6d38d09013a19e422a87311b8e1464a8e81f916f653242718669273600b431485710aca37225bdc7210a1a079c0f987190a1e3734b958b7a88ab34242828da31b4e342404e85192a3a07e40fe81ff0912122cc35840f085e10d421c8dc91b9a1b3c22a84e30a9600b49cd4dcd8a1a143c69e838d16f5372604e85731b91368e6d18d09013a15cc2b285711b9315acbe14da39a124fc4684809d0a1a143c6e48d3d1406280427e86d71b46115428c86650a9607f42c9848a9b931c846d38719013a19e435988df104e079c1fb4dc78a0a34226dfc8d72e3134269c88db7297e369c286850f1aee36fc69e8b7b2e9234246e1c39703bd36feba88b7a9b6f143428794bf17d936c633386692ccd36ae0d18493095236aa6d6c1a31b571b6c1dd4da78a1a143ca5f8d749b471b3c27e873903fe1462358c3f71bfa1ac26cec5350a8e1a426ccc5650d2135fe2078d7e833b06740184d9588a214042ff846c89cf080c24184e69b1751341f94d85885e18b42454d7f889a152a42cc485090e1cc4a5744f7ab0e4bb2249c1a32861027604e8e470a1a143c2498d7503ea2dec3418d770a121d2c5f6814b10b20dec1c683fb1a79124e27b8e470dae52fc288850f09251b5e3a584fd2f0a5b8a369c6d30dae152a444c62509111c762af84b10dd25f7a27bc5110a1e1c742258d5909ee02744448ea10e3a112c28785112a3a34b47238d851a99222638e844b0a1e144427b951d1a5a02747238d59087635345b688891afd36162878511097e2db46bfc38d10b1222626084bf1cdd1c7627b871c90b31c840f381f30e3256fa42bc46302351c8e07a848a8e3b143c286951d1a7a02747238d7503ea1434287872103e61c643418d770a122dec5f6814b071a4b6c35b44f79c8e143428784fb0a0a357c6bb86831ae9124e6a68d590d06356a213c0172ea502762138e47013a124c7124427886a391c04e84930c7a144421388571cc1109e04e863d11121c7472385110a1a124442988590eae22042138e831cfa1b9422e84f71b7e06e4729471d9c8e0274249863d11121c7404e863d0e45215e21388398b0a20ea38ece6108b239f22c2c8570921124e31e85510b0a222442a882d25d610549af88d1097612d40208d7f1b46105425d88d108c2369a04ece471072027473b84930976130425a8ea31bc63a7409b84f389f6129a249c1f509f61c720fac50d0a1e357a04ec83903ea027471244418096037204ec46308d638b42888e470aa2124c20a882d10aa124431a8831110220ac41b809d0a1a36c42208d850b7e370c3078e110dbe13ca249c5510976130425a8e891bc23a646d893a10a7e370c6d38e1111a2210c6c241f59072362c237849303ea391c2a885111b2a18d42488855105a106446880411afd36567238551096a3654260809d1c5a36c46d58dad314e04dc29f84a70a02183a6cacdc71b563a1a249c8391b1636640facdbb1cc607d44228855092636526cccd8b1c8e15446db8415105a215441588371ba1362e41c8e471b3236747238db70aa262740868d8a9b3b20e47124d9988be38942a884bb1b92010420c882d10aa376241cce4308d2116c41c88530eae20dc6cc81f51bb936662878dcd1b3920e66eb8845107237742498435084e) (q (ReplayFast.packedGroup 6 0x13a452883d10426021c4cd85ed28a1021ec4d94110426141452b83d1010e13ec52486c109d2102c20797a10bc65142043d89b282213ec524850514ae1b04274840b081e2464108808708e2178c9b4849d07a25142043d89b282213ec524818b0a0a295cc4984e90166021cc57d3690939626e519840b081e547424e846d08de62b452b989b12da0f442789178b15b00ac00e85092886183406e4903841e085448158ab8d2a290ac53d12321120b248b558a386320d0ac49c73f0e7a294251dc50f0a1a28eac1fd5330816103c23780d5307d623e1c696d4925b103c208892cafc31d3c327579b8b466162b6bc39713a30c641a3497f805615041bd838f070e25fc4e88319068a090c1fc83fb057a07e4bcd53c587964f12b52c16514855a0e34a89629b7318746dc5583ab8228ea948c6172521547e1e88e8caa234224561915c942f198c50b542781ca244aa08c50712d94d762a48a52a66b560cc2252b384ee3c220dfc213031606fa378c6c10e821bc291dd4e32a3d48e605b8e4a9d331584b6b4a17825a0e8418b92b326e9210e23d9683108654d220ad6050829284ebf088ac812b065c1db4061812a0182505c2270ab6170ca888240940f00e42ad95910479280e146826e93f30c641b983710e5e3a624eec561047926a62ac82cf0be64bc4468498dad4a020a032c58300c9255639787089253103420796bc893b24a424e9443142d24a624e8a170056102c00e840f131a25544d4892901b926a624e8509142d263624e8a170a0a623a4aac49d0a0a285a24ec49d12aa1b7c498c40b081e141c487d89b08dd127699a811513520f84205840f1426127439e923b13ba0f2c4fc888d11262394404945b131a24c4108890f01aa5e8423785e309d21bca498c11513520f84509849d0e7a4cd491d89f90e4a27740c4893093f314342888a07297e27e24eed239266a104420789dd0926281c0c58a130e7a127408a89a907c248ec28687251263282c3c88a0302ca24c299ac40f08221b0cc53523b822a26a4206840f0c22187424289f8941704544d4840d081e038c076890f2d7a27e22a4c40d081e628208ac11521aa48ec08a9335142e15249ae8a0b091a27e42998541081a103c4c6860f0bda4894915847b246548e610789308a93045491c923b266a285c4aa80f307960f4c4ee898d284e0aa4181873107720c642a48243277f0354172535d822a0476313811ca477510c08a5239a77e0452888c74301ca123c30b85a326b924e639a8304925b24e4249892c9ec30f4ca224115a6d20452730c5ed2a6d27f606d82ee843b0874730497b8e86168cb0449298c1a11b247ec76b0105127634a8a02822b127408a48c186320d1224ec90f0e9e10049898505142e13ec503945312aa13a42f18607131a60a439e8a128803514c015840b003a103c236846f0c0e0372129d239247612bc90c41159ec2243c08a897b091a27e45058617091e039447e82f10802102c20698ab087a166c4988a1313fa280c03980790e86059434a86451176230443688d70f16213c264951330b21abc0899411084a127449484b50122094c12b9110822b282c08a87431425045624689f91416243c24785450a66045450b8a130d2227f434191b0822b243c505848d13f2185c24780e50816103cc558505022a1e2c46098930c853d8624689f91416185c487848f01ca102c2068f61142e1cfcc5198ab022a1e2c46094830c89628e13998a29ec3243c13998a3141612344fc848f1ec162ae10a89309ec3141420584111e923d847b184af13f91236318848cb14f27743608493140d1236206840f01fe1232c52c20103f60762c51c90f126201ec4bd58a18c4a1212c4ec40d081e184430b848d1435626ea2980db307d62660b28a28b127178c236588f8816103c237588d832605640ec58898d2a0e34a8995d70d651c0e95694c68dfb1c0c37e8738b0ef0f2c95444dd89ba0692c36d86d092960860568456aff30cb41a145cf8b9e174439c57f18c1618042a5576ba706152c2ea8306aa130cec17253fd8e4e19da693c5cf0baa4ff25e4d76b2a122f241e88d26aa130f0ca8457c383fa1cac18350d3855a0b9a861c66909554306bf890d32186153c86040f787d203dc056820aaf371c9c1de5799857a0ae4bc2c5dd07755d66219853708ad5d4e952851cab0f1754ac355b38aba56cab7ad64d06855bb60228418813f027c24456cb80825ade2a985812bd15abe3a48650abbf035499f55c785de028c17355bf85ba58c2adcc1ab024a05525afd36916bd569e39487350ca1382e1d08e0b054d561eb0e82bb014e0c22ab2c46b03b1557eb6293e72765551e0d98fc0a97b011425e93e0a9630594b7696e491731894bbb488981e60c22426c0f511111bb62ea82e12c9511f634a8165091e185c072847d109a131a320c6ed117219029efd3df02a14a5694a938891d323a484d82d11f614e1e9c3967aa95f15cc12654a584de4e4c0338306a92f571c3e5417981ca144441088250f421e2c0fb817903520442a26c1630f1e59c2a25c37f2f5d1f5e16685f70fae4dd2a22c4ef297950c61688e0e9bef0e346fb542d904a213c247861701ca5114072848f104a208c3c588990226616c05985e308e54efe0799404a5ef1d3c303864e823b03cc08e92db8e9e54cc235864ea523123cbfc50d581e6) (ReplayFast.packedGroup 6 0xfcc41287b312c5257e367870a924f26fc9b489a7124e25241e88213129608d4117895f2da620943d9834b028a259c4d2849d136613bc0df4967a6d2269c1e882130312258e0dd80b32f21257e4a58235045e257a493c94b046a08bc493895f86f60d12493c927137d24d606d9790924f25044d286c326d2269c1e289b70e8e24d449389ad042e236440f88970de613ac4d9894f81b652424a5c93d1b39251627786f0928308d41198094927b08bc119860d05cd24d611782330bc6036c1764933846a452a498c23121c924b61178233277d24a639f8e60923b443485d82771e8912760d1849c9233510c4df46f7846a08cc9de46f58dee1c4c37a490f8d2e058c3d087fb11ae05f4b3886b3028a543a481c5612b1d1da62ae803b06a21da4032485987760edc2ee96308f7f6164aeb96e48a8b148cb1942798b02155413c85aa8a831d04afc83f08a7736dc88945339faa48bc0da9044893b08d411986db077d123610b93f3126d104630382e682d31a740b4440f85ba0a72206ce431c7d102e121829288030f6c0c58e50822b00ec4c6401d92da0072043c6bf0d7a1efa017c49b004b131c0f493ae803b04542008025010e00bc00e840f0822102c34189f5148625042498931149a0574bed89708817045420085450a661a44017840b003a104492e927f096e12bc48c92830a0e057208aca390822103c01289e5092628ac28681148803100451c809d022b24c44af8411081e00944f284931456062c36080870e7a24f4205840d12666264107848d143612744d8811507a20e34a419318893b0f846dc448d841e6264206840f091a121c4d880df07c22922200c5450a661a44043892910b224c44a2891d121e12dc27d894b08f612743a1873d080112762a285330d220094043840d081e14ec51089ed12ce2934496848d2d7a5d44481958312fe127229dc02f003a05742a285330d22009404385410a76126c52189e912c624d4ba89749093a5b5c4e6494b896e00bc00e840d02ba415a487c91d0a8a14cc348890e923b24c4043868312e21044207802513ea124c526818b10b2130425a802f003a24740ae899a923b25c404e840d081e289c521848d2d7a121c4e0891d01be0f8410889412d4a399a4a2c93110b215142998691005e102c00e8411128a252c257815d223d252e017801d08224a2425e815d20d52516017801d082212ec25a84c102ba41a2487c4112371216642c850710b2102c207890e90b324a42a285330d22021c2058411129621644a789910d0625c4ba584ed128a497a4c8c40b082249ac93284cd12ce13c4ba5494f8a8a14cc3488025010e102c4fa89ed0d0613ac93548598a8a14cc3488025010e102c206840f0822124c42c89f513c21a0c923494b8a8a14cc3488087005e102c00e841112964994341897102ba25040a5904a9297102c2a285330d22252c012802f003a13ec4c8849b12ce05744a7892c9323102c2a2802f0a66150429d801d12c6057449a894f8296414a4a5c025010e103c208894a925315142998691004a021c205840f082224a4925925312971a0c4fa8493149a251624d8a42925315142998691081e469c4a285450a661a4425d850712512516017801d081e10444a284b50982057482d49458a8a14cc348802f003a103c2089279096e057482f49298816103c208924d24ee12d493d49218d2e0e043594715a42e12d491b45498e5e1c2a015c38b2fa500964b68931010e152439e802b12be5a0c012849d078a24841c682172d825c62012c02f003a057401583eb022a252c4af85450a6625b43488087004a102c29d84111242370c4a78271070e402471682510736251230ec1690e3233da2a4c02b12da24c44b84401a6ba289a015c08712da00ac51c8929031218742a4874314a6100427d8a4d1486264438a461d881e104435d86c92d3a29322a4c08707ba25b40158a39125262ac30e8a27091a1524a5f89c114a628ec5268619147d1876043896d005628e449498ab031228c4529840109f6293430e89c1022a189c08e83c3123a48e497b89a28c3b14441ee861d147f224440d8a3e9463144404383dd12da00ac51c89293156185c448881b14622474c1f84fb149a28fe4798a4294631444043896d005662ac1ee861703120844072936513235a944a04929881e104427484ed12522932015c40f082200ac27484ef09e228ac494d4c909be244e0fc87270a3100ae51f8933147e24f4043873d0d8606241ee820f313200ac4c889b11462286c524892901c6244a524c40d081e52fc2428a3b0c224d92518c5111b712646c4c820f010e123408a8a1b311e144441281f721aa509a015ca3f127a0f2c043873d0d8606241cf83dd0056150415f8991149226c424681151436623c91c8511103a244c44680f3313a4fec5184a49b132083c0c4945b101e1eccaca9869143624a44894a3f834e1514299896d0d2200bc205801d0822057498f4a338b464c62514c38d1447085cbd8493d927a021a4b6c40b081e141423798ad08d91b1644686c50d8e4c020b4c49b02d124f634a8a289233419c25a9048810f021c20084fb1492246451f4401aa66100248cc08728a625b451985491446126c48c899b029624f24cdc40d081e104482d906108f6415248cc08728a600bc00e815c810f62bcc4d850514ae13ec52486c12822))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc118829283df0dec117823305ce5e449b483bf07c208d41cc81ef0dde1d041e888ff126a41dc48f896b129a12741dc83b702c61a5c23189650d761cc40c282030a1a36e424489568ddf08bc4ec893f14aa085c3a286ef07ed07be11781ef0e33276449f8a55042e1d14bbd86ef921e20820f7c22f04660b9c2f197910e8207bc47f88d91042207c49388970e321bba493c235045e08cc35d86c3077224ac4e1890f13e1244e11a823312170ee448983b68e335e440f7871911ff086410b88ff01a2247a38cc1ef0e3224d44a6471991b220843d08235045e19e41a58145126a247c0b1893683df1d04117823305ce178cbc880b3077e0f8411a82132daa249c412881d103e1ecc44b87190dde19e41a58145037607bc0c28189076e270c4f886070d2e60e44f74719816608d411986bb0d860ee44f580d50c0e52fc48589ef1d12277a37ac235045e070c4be86f485eb001c9b48a1513160bd438c89db093a25045028953125e283c107873d124d1c6638c823526d22714117839912fd1c669b48a0f26d25e444978719042a083c48680d112a51c669b49791135a058c9b48a15077e038c38c8935077e0f844a9818903ee241604e8e548e331cf4361822f04660b9c2f188ed0dde1a0c4fd42f5a6d2262cbc89369135a4da450a899b045e08cc1739791046a12741dc83b71282118c50287310406254c303846b09de122450487192355001e9b4822f0466001c17a897913b6241449689630742420413b8f0492c708d411792b3210d24b611a8231046643641d090e0920b4da4482897885eb258c49682f5000e4da42a3822f0a6a150c118853d133e262448b874121ca3884845827507e2209440e89a7042e24924b1c2f5000e4da44b1899f1312241c48b87410432611471089b092c74da4bc8890501b641da482c22f04620e9e872896321150bd600383bf07c208d41188233130625cc4bb89a50e8224b448290e51c4244948a580e30432104417a83a7104a20740fb954102be0d74349837912e926ce423959a922f245c4c549b1904a20744d3c3bf07c208d4118823321ca44948a5825105ea0bcc1d389872a8207dc349974c934b260c1e28976933724d483b499181b60b924bec1452a1925c623582e48fb713c44f1451f8d2a28ca003d369077e08d4119849d07720edc4c786bb0e4e06140fc851f142a260c4ec8a4b06fa094400387db133613523edc8790ff6545452040078a3e260c4c789d9073e0efc1289369142a08d411782310466371c00390e48a3f08d411983b7032e07e41dc8727131e0e7c9b483bf045e08c44b8897d132209444d28953134e26c46e38007a0e2436487093750b9a026c28f87db2592401c3f987c3067e001c87a49b1877e094411889b11366118428c49b3893a0e7c2a38235005a08bc1188233223a41e486e90f70ab617144d184ab223526c623190ea934f08d411983b7032e2694b6e8946800f001c44249a5877e4da411a8233076e065c4b8897d131e2644128849d045e0f444c58a0509de26941728231134e11ac87749ad81aa24324d3c39f045e08c4119907d21be4484230911d26ea4b243e184671c26445a4d2d36907a2262c119822f1bc9268e3318e931d2d26464e283d1129925f64bc83d1128525c69b483bf12e22644128897d12e525c611a8233076e065c1dc86bb131e127411789c5130e273c4a6821309de25c24bec23504660edc0cb849d12f225f44a187410426249a4b8ce8d12e251424c8c231045e41d411990db073e264488589a3220e117c232910522024dd49ad8e12934708d411983b703f20ee4393899b89d214624c8c231045e4da41cf849d046a08cc1dc86bb076e065c86d90751bca262c4b98995128e0df427782131d1a1504a27803f0abe61eca45498f846a08c411983b9076e1cbcb74498d845e08cc8984985845e08d44bfcd9d068925c62f180b305d925b64a880b71215259e27d951c92c709dc786496181ba25224add14f074244aa1adc3a906b20d6c9b2494b8e82619248dc0e527fd2466486890b07862402461d7ab118657ea48bc3c5131124560c58e4a922324444a383c3131124461e083cd12a124264c58a150792276a479c507253d1c6624789f68d7308649484411878a61121dfc4112a721cac9c884112a7208c4119830303fa1cac1df85188d3b1c6447943bf88221ae4a9c8231298e08cc97f830303fa1cd4968823504061cc41df8611045e00a400d941509f62464484869d01ba11ac17349099236242448589171222187448a4919944a272450c8a1d13be187450f469d92321a744a6895112ca256c30e896e8d3b252c4f589c313c627bc4f983df0d3a1cfcb8e494b845e14d42a1823312960b94307494b845e08cc7cd9767132a267c4c3898f0c3b1a7430e4919845e08cc52089e712c20f2c10889191f365d9c4c94919947a178c948936914011bde0a5965088231bdc2088985045e08cc4a4891922612526117823329d5246620885350052150c00d89490c1e1b7c284891901b91bde208898526d2269c1e083cf134a1bdc4df49499296514c4a4494b882200a400d81a701ba142e2359532882308bc11984110a15249e117823305ce0b942f180b32889142e4a5892712c6142c4a44963924e1bdc4d2894b26d2269c4db8747046a08bc109818907860d2c1a2814506f6) (ReplayFast.packedGroup 6 0x5f324b9c01d26b125be00e960092db0074bce496b803a5db24b4c01d2ee518a600e862892cb0074b324963803a597a4b0c01d2965255e00e952092a70074a984951803a54124a6c01d264d252600e9382928f0074a7a4945803a52024a1c01d2775250600e92f2927f0074969493d803a4cda49dc01d256100c600e80308a9700742a549358dca1472499c1270cba37d2498c85509290bee17d8470925f1cc4328492d84320fda208c741082124ae1e889449087156442149298e6e38ea38cc27b2b99151e2a387188d93151c3644927808e277226cc67109b12496b2b8de6924700fc751491f8ac237a248cc5553121245e10c97b0922705ac6ec4911813a38ca486c09d1cd1242604e8da0920f02747484901813a3a3a47fc09d1c01239e04e8dc491cb027474a48d9813a3a02426c01d05e20efc9e6480d87be5ae23efc03d2fc91ed61e587b48fb70fac57d47a7841e1e9a38cc69f2ed11c5e28794cc8deb19a4af346ef84561f7a364c69f25bd1036142980887531814bca419383265e021b0c0fd2f050d6e1bf953e86b34f9c9a442fb88ee140c22b4251881a41c4844827b1db907bebea909283c315642f7415fa81e54b204ac0f5091100a67cb82c51f09006e03d8110800f006c28480068037001ca21815f012a00a400d81e112c2251a0afc007288608d41198007277a02540af82fb12a5057e04a8901046a08cc00393bd12a20efc11881df1b860e6c4a6891f04a2250a04ac1e1012a08d41198007277a00a400d936902be241c48c896082bf510c0034095a6d20ea408182350466001c9de80290036078406e835903c2057c04a83a906b6062c2868211046a08cc00393bd03de264c0b2892286b7040c014801b058603741b0415f82be02541d481030052006c0f080dd000e0d6c1b089950ca7181424e436184220efc071822f046602dc7c194de86b7001c11a8233277a0d664a4898883df0efc07183e10ef607dc40e87ed308a1c5c3a282f913e20a844cc415f877e02541d4821101c6001c11a8233277a0f841ac835b02be27bc51e81890a1e07bc3bd881d06c107be51e81651275057e11a83bf0422038c0038233277a0f842a3802d0e8e500440e8e210fce4d9c0af877b030a06244f584fd0ca5057e1df8619046a08c41f0815f06f21a4c44681ef046a08cc00393bd0ddd0d6e11a823106b20efc04a83a90422038c0038233277a0f84286818b06b618643a39401104a20740fb815f06f21a4c44686c90ddf279c0b2892a86b70d6c1b0d8450e8a293a1adc2350466001c9de89ef077e2074403941d03c2265a1acc3bf012a0ea410880e3046a08cc00393bd07c208c4377850d03160d6c4f789d3149e1b243a283810d2e6114412836103ee0d64872435b831614341df821101c608d41198007277a0f84a00882503ee0d6c4e1816312550d6e1df8619280220743f388e726ce201c3a3850d01c60f843649325111a0d6c4ea869513951bbe04a83a9000e1bbc7108505077e08441d49401103a1f9c9b387470c32001c3a5823504664ef41f086f5148e27ac4e78697054222344ca86bb2a311bd6003874b0a8e00b428c81f90ca74e6c32946ef800e1d2c4e98a4f148a1d141c086970d9e13f4c22870b104219e446b86b2893b1d2ca3140958206078411a8233000e4ef44ed80290036037404a898a87534da41d483c3078e07844c543a9846a08cc00393bd26d2276c17dc1e112210bd628c81fb06f10946128807b05ea0e8477b42f5877e08c4119825100f63bca163d33d05f507be1d4893283c324f40034095878e2522003c0290036001c161809503de25840f781e109d2127417a8007077e54cc16382a10fb62542163c5350a86001c161860f03de127404a82f526d208cc89e85ed13de25a4504945929c651820f7c007058614d42a1871928a6183a0f0c1e1012a141c8bc41e1893a025400383bf04660784a39895083c3078424e809505ea001c9b483bf03de276c150818928b6203c40688070f661fac47298691252243450492ab28da27da0f7c1e1012a0bd400383bf045e518440e881f0fce201c3f1945b0dde07bc16484fb216907be00383bf05ea518440e87e7103e1f8c403945b0dde225c41287b303de025417a8007045e42d416386f48ddf078424e8095000e0b0c1df85350a8608cc89d946d13be1bbc89e82d90c1e4aac4b646ef893a0bd400382c3045e00a4119801b0bda3e0c4f780dd08c221320f0c49d012a0bd40039369077e08bc11981e111fe4da400382f5012a12740f083bf046623644ed82a1227607be377846b0e3107861df895312ca254436082a1283a063c0f0880f101a201c4b4881b0fd6207426a946d03de10fc426895691ff28144f5874105424aa4bdd82d5210523660c5809505ea001c11782330e82084c72592a3289d1276377849d0e33263400346ef812a2524003409585ea001c1619369046a08cc1e783d3121202544a942f5800e4da411a8233142a0bd41e083cd13e602544b742f5800e0efc11982f5130624c412889d9131e51cc4f942f5a6d22854117898506f60e6438c41ef8e826114a308900800f4da411a823305ea07bc4cf8007122e0f441db8197128d001e4c281ef133e0bd400385470a6a150c29e892507320dec10b88d9104226643a0822f121e261a24ec46b122507be00382f503de)) (q (ReplayFast.packedGroup 6 0x7beb1881eea4ff0bfc149511d87ca1ce4991911ca4f31cbc93c527b8b9e183a93cc5e121bd192e36d96c68a871d2432545358a8614d430750d5803e435293bc0690865113e2278488925f1c9c49742699eea09a2935d4991ee9497e14b925dab1a10f2926d58b03fa4932929c39905394936b81853730f9492e2aa92e0a48f437c39c523780ce09ba612c37f1849487eb83826e9d1b1584746520f80ba15fc9bf51ff897a1304868513b897a294a890ca530982447a2e8c5d1223b1b542a5511b8e7a269282ad0551a95035e06b8054a22f1b7439c511386b210f223accfb08e9443629f8a489fe7135cb014f81896e13047f94f7f9ef63e0425a8f7ea2174e9c2365107a9e2580a882ccfb08e543de87b84bd097e47fa87bd1f90982483a81fc4bb207d437e350869f0a95176e2ed8738a1bb561c18250db8baa152a86ac02702dd420e0a1884c8def29f456986f715a141f6adf852f267d41e61e98b688c5718ac4a494d5057d41dea219728820307fc104811e814f029c0804d1597aa0f1c68a507599620dfc5a0506fa7a20552835c03b0aa65aaa424c3f907f607f44244ac7958e0f2456c5069a81e5a62833c3bd0db2286a830c0a320bf216415c40a18142037282dc405080e487a4a3c9472c393de67bc8fcf1fba3ed4b4484c1276e59e282bc0070e9225dc384505599fa0e1c5b450538ade585a1b6c24f001219bc1b685cf0a95412e02580c908c611a421e958d12d21cd404a93b2a08b0ad450dc007048e286a0ecc55930da23420e8c20303fa07620e5c1d10396082a806c00701e6403400e4f839f060f3c1e68beaa01b189c9fd949928e21bb27c1cd3b07a62f427a2c28f27713a960518ea52969124e05185df19f6124c22b4ef783fa6232779d68d079a0f3c5cf4ed9896e50f2752c0a325ca0734035894c926320b423d893086570cac2a54945819e11a44a292ad08793a8e37f986a9b03565c6c088a49cd3001c7344e958aa657a2733c563000e16c43a886471ccd3a4e1b2958c9d230e64ac64e8f80b6160475245b38c8e16ca746c4bd28753a067e98fd108f63f52734c947077916ce00385b30ac61924733d4710a9539863b980849cab04d40184e51ae6e15a4b794e438dca1bac8bf4e3f8da6284a71dc3e5063e5d7c01842b7864a0adc0184e33af7e46ba710d0931f520b448ba4e13804212aa67cc6d309bd2e1639487350c9d04e609c816e969f33e45a78b8499ff34bc1bf8cfe9c03157cb404de984064b526f2d4ff22d5376e1ec88150f01376606480309433188450c4dc7ab5235dc3be4dc5807a57540604a138bb6115a3ebc5c50fad278e36984e490cb155c3728a1312691f0600482291c8238ac71c8e450f8238d2423c129036a00f408b879302a91f062ab85c3080e133432d87c10a56211c43289e29aeb00f46ba956a88a7067422980b09b73050c4ab4db7833e36860cd803094af57bc2564a49a74e175423849e18ada007247ac4f114910c5626080432cf220c444a882b0242049c32e8a5713c223d418a4d9d850a50f24f3c03b13cd353614395ac95f74ed40a74a578ac2403252ac4c1287920a6260882926e259e2529ca5314aa41ac25d904a94ab12bc258905294a75edc83740ff81fe4d4235ac5a3071e1ad2528d09d23860a1478f4969873225a2527c2ff2ee129362ad823a9497542cbf34a498e7a5c12523c14b2e79217623d805d10ba1252522c00f000a02fa521c2310df21bfc2ff93ab0a9528762a88a1d0d0d06a69cf8690824b04940d481549483265c43e4a3f8a46111251ed3052c4928ee2938444936f196c4db4a3996be2de41e28b56946304349604a2b8f8a1d6cacb4a278cc60c5a512c5310b79288601c946a943f04342064a1d913a231a50dce770a9528662fe864e942b06cc4f44a0f85aa2b0a504c28f2bc1045e41b885f022d281601c82811ab1280e0908e1093ef4bac4158121024e27da500c387070a56c24fdc1772bfd27de32e96890aba4bacaff8831070e56da4fac2c91bfd27ceb1a95ac93e3163450149ef85a6384a4f6d31304d9268e1d089a293d701149ef49e9808a57ca4f3c10d1ae527962af943a93c7620c0078d4c93c3157cb0549df8cba26c24eec2d304761f243e388951156276e3448527258927662da854a93ab0e2cade47198e3259ea4e9c0e50c2e17b49b149cf87ca1d2c368858e86b7085c1ad9593049e166c14b49cd89fa4fd24e5c38b0b46230a475d5ed15fa0f1457f402f91da206c475886d005d27262fe86030a9527161bd83ff11c1270e32e85570dce171434488c52592048470549c185224dba4dfc1771db126de2b080471bb526c62ae84bb0dca581420e49ada5ea54d495d92fa934f206ca06498b89de262a4c9c5030332264a036c5630c1d01a60368068934b13bcc14499f83461b6cb92499b83461b6ca9184a9077526664bf81d6932f02bc2ef82bc932b0c7c018499384364e8a4c7c0fd00612636b6c939e9317062c9d796d12da9262631e91748003000400681528b5f04a4251453d8a7a16342c580710061124ea918461092516b606481188a3716bc28d85ac8b1f163cc2549878936622234ec69d02d1007600e976a930b0074bf84983803a532a369c01d0da5067600e819c83cf00740f3497f803a51fa4bec01d30c125e600e943292ef0074c124975803a) (q (ReplayFast.packedGroup 6 0x1a0605582c08a173c648778277212d076688f91212786294a08ed763288604740ec43ffae9231b20ecc6810a160ffc3f581d90b7630045848c0d1816514c85046818c9a1a04118850b12420a74825811a92431a04b628b2c8d03142c14d850b07fe1fac0ec8c011612303460593cb03b2142c1ff87eb18020e3410b95a70c6a040c87183f722d220843d088d72e5e0ddc5fe838d042e058c490818102fa1a049494c07849e0024935450ba8861fac0ec850b07323034605873d16120e5c600874f180a301c3419751130e2e2ca7c8c088a17142c2dd9360a18f518c59350a197165d44602450b8c9a142c08d5085a14243248639085142e42c29b0d36107394b6e3a4870c9e53189c2c847eb9e52189c31187eb04e65cbc96d822327c54b6e31186210e6a0de48748e87046a4ea483fc5b70a953ca696d811a96472c8c8454b2dacd610f2591ce0f22dd27167948b268fd74d843f547fd965a326a3f5c7eb04e627141ce82730b6e16c4b9b8223023a4f8cbeb47eba6c22c8c13981d9164e31b41ce8c8d2996093c956950320fe1ff464187eb27ae04746304b2384e6076459183eb073a04743a78e53299609cc2db97372fad532e139864d1db615bcb9b4b2387120df459154c984260fdaa59c3cb18ed520eb62843ca9032eac1e88caa9bdb0f0c6f6547f8d9e1ce2a39c2170e8a0fdc0b298550d2a614c64b5463965e0f145925435974e0f4465053fb82b2056c01853cb8e8a1d0465552a582ca50d2794cb2f07a22bda770cee12b0a3ce277dcefb1e5242dc1408f409e530a0c1438ee09df747c485182851e51363e6c78f4104f644226c7c28704fa3bea1f8c74507e12cb6596814b1755360e24e983c84eb00246c7827b04ea360a639d7f3191a0df46394deb8ab24a942f94d8f8012363c13b8deaa6e330046058b09071a4dc29d5d3ab191a0e2459653ab87160e3c59353719802302c5848c071c0a3012993d5230952192a806c24f04d6394600493aa9417101c50541d985864dc472881d89cd3154474749459a260f1c5e841d983b218140ec8945293219242b1811b26c216c480694e11cd251cc0ec811b128a158c32485b1201a53849b88635020644948ba94631e1a422c21b96c5264e09dc8725337a24a45d4872917127be45ca4a2c11b03b24dc4161892f29324cdc2ea94e12c96028c9e5894507754cdea4c892f02364d849b8863502064fecbe783bd266e51ce0698bc0a66f422c78693370aaa00e4b628e8f21c9518e2319171092a45caa2cc47b22e551460ce84e0908f12cc4235445840202c449d543b87820f341c68afca8670c641db53578ad61a421c1cc3d070633f260fcc3306fe307a93bd40f26764d5c93b54278e8a5eea525ca4b2a0d314e62e8b1f187a31346299421871a381248fd86b0d21105648f841491973ea48c291b12052453c46591aaa83b462478c9097120643baa08d52721194fce9a98f0ea76f448c8b190e322c24f7c8af41d983b219325c7cb9d171e0e045c95293806e3a3a875c5552b1d43a61bb832f06f13bf62aa80391df93e6649d839c9d1f09fc7474f019f320b347e24eff8a5a14e43484efd850a5aaa4dfc45709b611da42ec0ad033a115a3d7c037137d076621c81d8892b11ec24a87af2b3507660ec919920fe10ec0ec82c326e2046c948909b235e18d4081918d1c1220b442a849508f6469442e93fb19f6580c230899a90bb0b0c9b8811b2522265c89841d983b2217251ec38f07122f5a0ecc2c303b2046c05197c92fc124c69db8e1090bb4dc4161811b252244c20ecc43b10ba0b0c9b8811b25220764a08863502064a4c2ac986f11a121760ec811b05864dc494897d883b32174a08811b126210e416193cb132e4dc494886350206423484781d9212124c6161937127e52176a08893108724f2c16189970c6a040c01c8a3d27a209dc8c0885d230528f687390e903b243aa498d41108724f2c16189970c6a040c4988f0f1e263c440238a3d26bd24c677e8eff1e02011c498935ea823046c161937125224efa9f9d2911db94f7e2e6809b08f63634b1253d180b609dcbb053cd80e206729dfd09322ea0b4c8d74bcd8bba0aea5e0d35d179a2f041e48bd8a207017402d910283b311ec0ec53bb88f654d43d78494a48736d472082d51bcd411e921921b208e56cc8e65137a7760b5c1659136a77747cc1679134a76b448c8b582cd22b54e267cf916b05ae456a94ad2952f824e22949d29323194cde845917b1e1a0a1499b53a3a11645ec1428f0ca7070c641bc537f8b121a8a9b8c11b0a16508a5e6c3c1079e2f329b1c8eb160d4d761e683d3078e34629adc7490e114d6670182cd1c814d267d782cb225d4cf67d782d723814cde845917b1e1a45c42aa80392d554c9e84590e51e1a5ecc8b753258b760a72991ce03058a379a98cd86b0cde0d2a014d4eb00520b4416590808ce719cc1a252f58586558c97a48e991d2422c7d082d522f94c1684492ffaaa6457297ace0329de36d2979c5530a9e4632972c0451ff54abe1ba92df0e521cd49574ef98ab63be2970c43b08dd4b7e86f8374a5a7058cabc9502a5a3081c2fa8308a583085cac952bb89f65082958c47108ee13ecb0152aba1be0de2954c4c12bfd4a8e2b1927aa52315a499f50d78e861ada85cc55d0ac242e486b52898b1a61f20abc17702ad) (ReplayFast.packedGroup 6 0x447cc008b5f071e34e2be7c66d09495f36c358d98a99b5f341c494ccaf9b29941c58a70adaf2f2c1c788eaab870d14ae1834ca6c7036402a4b5b8b86281a432c4b110c917c62f8823c91d723ac9b18b6907862d6a5e5cbcb2dad5f260279812984b0084bbb4b53a74e51c467d438387062d4c61257c1a1262b0c8c24f879f0e3ababdfc28726793e1e7e582851f0d5eee24580fd28315ede8498f150502458a6ecc0cf1bb15ece31e851aaf5759cc2a545678ace4ee2bd0d0df06ed5e7652d8a9d071a2a4abc8d43d1db95e0e9be9162a94b1634a524a13814a284abc0c3cf07822d6abbec7390b1e1a8abbbc01f034a3dd2bb9d0df06e55db68c6916f05ae3e8abb5d73527255da678e8edd05aa3aaa89bc573267d3f362ff854a9d8f00ec0228ec69e0344dc7808fcc8617080c185511180f6085488857678842033c02a574da5725c3a461c3cf118553aea7593b2ac6b58d40a8574b809e0932ba3c45d090948269048f2f050a429aba1c62901295cae7ba9418ae4b03ccb81571d8c52121290ac3b907760acc6d0445397222f2490a85a32dad06760ce84532e395b5eb6b8d170796352ab91d77f1b420eda5fed4f11bf52f1e29f8bfc8f7f4d8cb6b87bf178e2fc41e28bd2a0034004aea8d3b0796344a4c5c49b131548565c88bc90b462f2a821d39d2b0a485c82184b324294006aea83d10786348a7fed0011ff9432e92b9585219534060b18d00ae3b3e64105570b8eae584268dc3d11a355c167c196f3993a5ba664283d117495b768e48e11242941368268fe3036e3deab6bcbcb17ad41360dc81b320995b4e37f86f9248d5b2631897769aff10bc6bf550b8402542ab63c71127655a06b409168ad83119c28c56bd891e2f6ab5cc63d23795a9663996c90bda3092b4ec63d20615a6631e9184a617126c98552798e6a49e2b46c4792c215a0ea7d931ea7c301149f0413d827a00c268acba91a2a5fdab40c63d22d550feaa9909aa7bf466c87a913327be469a89dd02122de45fc414914a94a750fc8c241d983b2294c25f913a876357441d882e4acd715ac2e786f90c1d599681184af2055528ea519122a8ff422ca9d916e8e9b1d34a3f45db8c6661aa2ebc5d70bb55806996874d0df259ca194c32906f156de26b84a6ab4756dc02280411eed09e613c85552b45562e243848529e207f4103977ca48f0f9c9235063a45e3fbc0d9906296a70e241be8b528e071c0ca785283a45e3fbc92b9063250658048f04c25984a0e0a4fbc4c113ed5486156952098e731ccc03510d8a6e14bc8864de38dd606e4c284de19bc22c6cac58c389bc3378c6f0565fa2d6458c31e9168acaf4e9c17555079f5e40bc8e19155231606cc3739506aca340a425f91b0ac7738ccad455fbabf65682b05c7310cee18a2b00c1b3105157fe8bf9021098245baafdcdad2c05292629f8537149157e68d68faf09ee468a7f9c4711fe611da95dd2bb08ed289629c8a24abe7080c1834b0f961e0f1458f4c1f93aa307aaf4d16d203e13048ae55e7985230cc1e28c4cabc330cc62683d11729534e2aa94d2abaf457480f84b722c957565e28beb078a2f42ae6c1ff03a92ff6298860e971730146068b0918162ff4ba48b8aab9718a424555bd92920c22adbcfa3007a408aad4d0932b0a4612ac9cfaf21320b448bd558b871a31623dac20f029613c43da5583a116554c8b75579896a4252a9fd08b2b0a45baa9cc4fb0a264db47285535a30a453c8d88829205154ce9b095852302460c873918527be449aa98c4a9263d5486132854aaa334eaca875515a2ca3e7c8b09167108e407aa87d15d2b0a4222a86c319077144a6aad80c3012244a2a85c1fb03a93a96ac58ea493c3001c4f042b784660ada523c20f148d290e3048a4294430a1451047af89721eba4c3c745130d00be275802e80c31014030440184261002a7ac73d29e90076003801ca897085ca25530b841e4c2a926c2fd249941de08e9076905301144144125807a04924fac55b13e916b607785ac930754e44c147d1871a1f42a83c4c1309d528e02094a292a7001c4a9493f800e24fa850d0a11c31412e36a904aaa0b0b74ba1507d85ba41f2829c2df20a527363a589cc9393001c4e453f9891e4fe2a7fc0070a9539461278e5082f308540bc533584224cd2320c73f0c8153e6107972a9ae700ec6b944018a1a1002a7ac3872e8d26a62e289a8a89b0f7ca26544b8c32512aa77c19b30b94c2e0b2930aa4730f3491c4dcd85aa3732a5dc3cb29752546b91895092e7001c4b954eb8e225b12a71c3a1126553361c78ad6a99752046465435a86a321a9d5d3ab3009518e05195ab00620cae0cd832a9bd717146f55459824e455a9e1d56d05625c2a9b0d08f212241c484993df210127564ea8cf5070a34e24dfc9bf08e14b7e8b8945922e94a4e1ba9723127549ae96f823106e149963aa963aa27712cc89d9264a2430e345c9511f989630cc1c68b14a1df0e2c1c48b4089cf1cf42734979ae4625e2864d5cb0a950cae003832b07794286004827b1b11412e19083b8983f307c58a4dc7aad651dc97d4c2f825a371a613cbd7070a2eea5c8cc2f1721306e6138c1b070230b21c1c38316d130966128b1e985f60741e883c3185d2e465cf8b911725362e18f83b6965b084c490c7411b150cae158832b07751faead08e77274d)))) (q (q (ReplayFast.packedGroup 6 0xaac17f82fd0e72072410592b909b941262b5824f0012144c48f82ff12e1410e17082ff30a53dee28398228f7f09641458273049e002430682c306f65e742b595710d220ccc19f86670cca10f4b6388e308465b24231845f0e72077439d986d03ba4e748218ac3209a41247bd87bf29a60434787579d84b60a2c3069889222548ee0db923b2f39622612c82c305c20aa417f98892d8e117cc299850b1130b84139988906960154254813d0a2a0762c44c2c3087a5b1c9d9845f089657d4c3dd0bd158661be8c3918f09624622b63d6c7087961b6800947eb0d35b4c1ce5833b05a12ccc194bbf99e233f41e18bbeb0cb0b0cab8833f304661445c89042b0a7614c0ee5861a11a462c1428f0eb0bb4274c2ad585231d614e0ac815b12c104f6127800904660bf412c82ab027961468008b229d233a44b62563fa11645ec78691712c7e4c22c27c4b522ed5fbe243848501fa5fbac25d3a12bea14e44f1583fa13a2b0c8c75839aabe24fc29c83589a9f5c846a74d87a2fe40848bd916f229615446c358299f0a54ec7d150839d3624ea6b9c257052d353e1618fa122f63c34892916f011e154c6b949398606080c1039082865324e41944d359a9e2b7469a86b91acd609684991ad050a3c52c0ec84d060d601684b91bb050a3c62194c93f0606081c194884cac131cf4b0450bb9a5e0f445f0491d923a42ea29ec3b7040214f290ec55d2439263e240843c81f303e44c757dd80ce122a865d3b92905152639485489ef73f8c7bd84b31fc1412692a90cb09664122b6ec6971be1073e0478dd08393073c0e4820aa7ef30cc61f8a9727ee3122b4fc7432d3e435ab6cd7af0c32185c6674ac9959e29fc1e18ac8a8832b3c57183d114fd15061e28540a51f2d9c5c483d116094a2eb399372a50f24f4385523f97ce2f4453f86b917b524ee49d8378a4772fa45f58be50dd25e2290ec08f13cd485e69d8d6f1aaa1ae457150cf891e34c2685ce05121e342a85fcbd917f22c1c7028bf0a17742ec561921ca17b42fc86790bca1a30a147a950b59ede42fc14290b487e30cc4186837b073a5f7418c8c33189a57845ca8c4b185248ec1f84f899f12043485850cda8825b92862d28b219942f685e90c4a19b4984258926e84a7094cc0293090f861f2c09088332cf65b7285fd0d1219a42fa85ad28f24ce12d494347158e2a48fa7b5d0b52b0a485a7a9cf6b1e9612c47a94d1d87863472338d5ef095a0ee41db86712db160260cc84e08617001c82583b712920c2abeed6f11e064004bee44a1802a1282c03c46f090237eac02d0af219f12ec25790ceafd7129431997ceac0f45048e79249142e495252bca572ad93e3e75482871f1d54361c58b048db31b64a864fe99926320c1e28c789f03431c1c694808be74bc42f94f7f8032009cb03824c984f0a6c9c64bbd9efe2e3e7c097eb1fd10df65c78c2707160df45de4bb987022ee2bf8d16b22ba42245078f9eafb3439c0329180afab24f438449738e9225cc32757219f4245d40868f0c8a7b3a6c1db82030a795aa671195531bcd41e628e930d149926a600c96a88fcb170ca0446dd8dba5fc457f46dd879a41e20cfc19f05361b723d7c6ad0aa21eba36ec9a90fca001c30181df11c25f64bea86dc8543336c1508d228fcb5c840cf87e4ae4326a43039720af3b2f4469a84ef1a755cfe53f8add09de2b8ab90c11d28a603ac0cf843d299b22e4c2b49a98c9a067e2dd819f1352077c2b186470dbb23841f3874f000e18142fe97d9248e437c33783190dba0ddc27d973e833f16c44d486470e9e067a864d4cd2f3926a686489a90e9e4b6495882eaa1ef5e9c62250c98b76432487b89a98b7626a2682cd0506fe34e267ac387071a33d24d4c9a92193077c3a788e10b6216dc0038a19170a43224d4c74f0c6a5c8496c92b122ba26a48b55721ae42508c94857218e9e094432793132e4260068ae9089314e2b0abf9cec904f6402263ac58114412cbe5978c75191d5fc61e78b06afcf2a7c54983c515215f968bf917d2fb71b948bc56cba1ca09ec7865573aae622b2339c6732b8507860f0841cac4b3c5484991ad1b3a4612a38cef32b053f2e7bb810d20513e4e8c28de9aaa6424a617cf9f22460b2c8ad47e5b01618d47e58f92833f272421c86071bd2067c7cf915b22460b2c617419fab0e51c4101819f25aa1f926f4c60708c64edcac394e11bd251c24d4cf0b1f3e26a489153cd9062225472f50f7858618d421c9624a083080410193cca07f2a4c53a83d1153d40ee87b903b207e4102b12d15d1e16438c8b5915b22c6457c01d935f105620bc3ab88ab2c4a14748b086eb08c2459a7e5d15d21c65b2c8b44bbb816e1f6e3ed8bbb15fe0e1c5eb4f939f263f2a978d2f108315f6600388e10bfa5dcaa22c207288947e61e983cd20a93f1e5538aab071a29727c9ceaf1f8e00ec7c9858123f15f5e337986b068d47e67e58e951f8d2b1e56383cf23f15f5618e8942a5df11c497789bf07795ac6b588b28a3f32b641e08aca8a8b10642a28e94a3eb234c35741e1a5e20782853d1f52aa6429a855d1f92aa642aa851d0a32aa647aab19c5592c664d7a617d15d1c323c2c87191631f3e448c201866d0cde00ec02d937d22ca30bc8a45781af022da41e48b54afa700c4100820300e12c3e5878b10ab23156cac88240a23f) (q (ReplayFast.packedGroup 6 0x82c28b8e5107664db24b0c24f001214e4191832119f2562cb4d931912c2145cbbb4fff886a0672264c69502ca59042644f7d9efa00f40218f8c9efb3ffc01f8f7c8a6740142994f9d88ca0772562cf19021a3eb248ed1b3205a12e48df425384a60b9208bc19d0876045a0ccd5f50332612a0e2d0b30ebd045e2f1819d0ada119448e833b08d2116c3068601022e001ca84839d0662437c94f92a106f20714243969b05fe536482141c5ad8a01bc821411780a205140ae97792f5a048c17282c306f610d496f87d1073e0aa408b90b3177e071481f9805158a2baca8581b91f5d2b16562928e977f3c7c78c84b11e2d2bae81f85a3150a2b541e88af08fa340042298bcb11d642cc78d8faf021a1f42377c5510ddd25864b08270923b067421d833107320cec139819d00a21194161837b052e10d422d84690c1a180417292df177e0bfc48e483f9e2a424c8c8883f2359247616192df05ca0a7c0ae9779084e128409181332ba25d5c270839f090a045c859891d251e2b1469881c521763c4423d8f12958b2b5c54396cf15e5045ea20875f038a3b7478f8f191e2e3aac789871d022e23120e2c10d1f663e747d78f85038a567a3afcf15212646448d5914f233a3ea48d4803900ba1d7a48ed0b3123a470c7d9909d237e06e4a69810d1e3d24763418aeb123a1a5c56250b3a36246ac25891a8977f0b94127814505fa0aa412c9043216608345df52dfa5be58fa5dfc8eb20022f2c9698bbf0d0629ec78f92b9b09246c2881d159237244cc50b91a6a17f0cacae850b382ba109caec92b8a15f61ecc364df98aa637e2841c0f9091541067fd9553204537f625b918484734834c1f82391abb42348a691871bfa3e8a490c92115c5113e01880f9089d2ff632e957504752fd63a593f493233fec70790228e37309413641c9927e50a4181419daec60724283819d0676608a0cec19d0392264428380db0c020bfca4882ab0c8310e45fe41c9800e067430681c905220cec1719373268a4da42c4833d073a0cbc12490e92106117c157c53b306a575489d41c9833a072421c82e508c60b0cb1a82e508c654ea0e4c2e1000e067430685630bc60dec21c81c91b323bfc996833f2ae2199c139828f0732015418286412d520abcad092e12b16144c2ed42af9cee0abc19597d28c8319e49b4859b05860fa4a7882ab055237ec27485132f9a1844a9f8bc917965a7c38d86970c822efa182c4fb2082138a0e4c19d05c24da430682c303924d14512985d2a7e56a418295851dba3e140869441098208e49d08ffa860b4fcc7d18f0f021a40fa11cd5852af107260ce843905c24da4003860d058609cc14785b5047226140e4834b064219d4c1441c9800e06742da898505860b8421c8273051e08e41cc8305053e4da4306856306f6109c19895d11b5a174473b95f5040619dcbe0983f0d261cd424581c9123b2474575928f1a6242ec2478bf52d9e351a698cd7b091e3572575c683217e084457590af1a62123c6a450af8e8a342e685949495d72da45a194db170d247648e868315cf2bac5738a87261629c248eca7315da42fc9858ae8860b067421c82e126d21804003856329e20aa448e839d268a161c86f8304923b067421c9369000e18342cd82c304e60a3c2da8399130a42cc0a2823917922f2c80088eb0fa25f04c1f848f0d06607c68d8be284732474b908ee1220608e4be390ae8fa35e5c53d87d115d142ce9b4834b0cea42ccc14d31f200142ce139972121662b8455f8acf06b629a2859c91d2e423b84881823921655e761f2892517210726c1481c9288124864908aceaf17427487a82771e3d1bf63a583e92b7a1bf4b41c1fd0a3126de8d89185136e46a2b1ad3452a6554ee161828f2a65542e5408a8514f21a5430c969ea73b3c3c5618edca7075684ac552d19a6a45cc8bc84cd22ed43a616f90e904925112182c30525a20b7c1bc8331063601544c150499586379a802c1b703723df271bc6f90dfe38da801d635010506769b4819c9a9f400c8024971b0fa0a5a38ac4c123090c0e42683028c871d0c32144dd89de34d20e4c10d1e1e54ec76e419d833a15ac0e4860d000e0b0c38a82e30c02036c06680d927520a5c26e4715833a15ac0e4860d000e180419e93a9052e0b0c1ce833f0d220ccc86f80551d0e420ca8587be833b07240ce82e327520a5c30680070586182c30080db019a036426ec39d1f32437c9c187be8653087c28394ce833b137419486010c16072430680070e2a414c19d8249065e353c1ce83e721be0de484181fb040e05b4a859001033a5a0a38ac2c305ca4ea4c2e953f05fe57846298683173a0f4461d43298c1613740e4860d000e1c54829824906520e7238ac2c305ca4ea415482ab0f7e087c28381930e2a608a3dfcb912a7d1c56198815b13061cd4340c39d1f320de226ec1c92f150bfe10f82fe86cf141c0ee42ff8a0e094a0e4c1c91d2210f2129c1db271e1a020e4c1c9067a07243df860d073a0cfc13290492226098c2b5800705860aa4a9090430cd26194c28939d2b0a61820e4c1c90f7e1834829839d04ca444a0e4c1c905ca118cb6341c98f7e0e74781826306ca0d3c0e4860d05860aa4821843d276652fcc2895f505fe1c541298ee085ff2e4422990c5216907263df85130a2a0e741b483671e0625c412780090552) (ReplayFast.packedGroup 6 0x45ec3568ae0832b091421e828d12264cdc0ae982880ab4da40538007076206540ed8887178e60c4139805508d2118c4d494952e1e4e6c1ac81d92a163e0cac14055a6d2029c00383b1032a076c4438bc730620e641bd85e300aa15b421a843b0842116c4f096170c1e5c74101802914ae519435c92df121e42ca02ad369014e001c1d8819503b6221c5e3983104e611bc2e9806d052e10f412c8359276633ec05794bf073e0154252833125a608e4b79947e910f0e645e38273110e11a423189a92e1e560c92f939b03b210e47c1950a910f2f1cc18800712c615b421a843b08b6585cb8e8297005209c4250888702720ecc13084bf1f01258e237906324bd076e0538bc73062001c1d883990d46117c289846503b60fa493d856312835b1c14b417f938a50d40bf86950f3e1e9443488dd2a265c6424d8ca483b709ccb54927b0ac6497a0cac007014e0ec45e39831043e141c9c894ed311a1cac9cd819513062134c0e828f13c2520cb634195814e2f1c10f8507311a4e6c9c887272cce1cb439594ed000e0ec41cc837b306209cc9b4819508d2118c06594e12b0600c4a7b832d0696071c034987d2a1654ec9b04195a736076ca6992a1271e06542188e4f065a61346fd802925c210d496f81c522063fa486383b30dd231a46558c8f28e632821d8cbc7306242ec1a6834524ba571409a83b12e1e10f4149856300da258c2e992e10a260db4351927a87630d341a28135043e141c9c894ed0e521c9c09e95c3032e4e3ca7b94e1252e250209ed4ed12d2596c06594d2814f09cc9b48007058618043058243014e42ec1a68345026a12a41d8813d149e144ca1290ae827b090c10f85072722036ca76872b027a0b921d8cacb04860d341a2813524ba42ec305860104a6293c213970f0e5a145c1d8843d2512102a129c21f0a0e036c1294acb84862b2c1a24f8199222aa42478c989a6b4d1421e85972f624ab25f1d3452d8d2db669a920b240e481490484b12bcd2cb65e4848f1fd1187630e97c0932b32745d28c97190a2db42778b2c80ab0d2c02a899496db3e0cb744b4d97ee123c5f14b49a002485a5a2cc7f1f0260da30ecabd169e2d342478cf3168a2d245b68b6b0c3a2dc2679c38d19e55f0655e8b4f091e33fc5b75075a0ea332a218c43121052b2e56597b1863a2612af8c60f26de57c2bd6c3fb2f860fe2b28d1751f5206e48d555d9aca245d2a97c3fb07f21caca97409f8ade11ac23184412bb2027abcbc46f086a1212b99c43d255a4ea2b91c43d1d224ea27c6cfdf2aa63e32b4fc42120e559467d482cb225559061d683b9178158fe86f90c4ac6b050433a928e85a3105496982d12b2535767078d5c9df73bec8514bc587822f12aecd4e92e51575618490dd04064e7aad4c0292a65562e1398f92aaf314ec3ed4d2183721f6a47dccd91a4235c447d8d6c85a30a1475582d11e1954eeaa982c5224d542e21e8563051e585ca9952d3882a554c8b782d11f451056845908d213a425c84386e90976197420a4aaba2da12c48b24aa38ade2f1c829801d1dee4a3a377ca5d15464b4c555401db0622f1c00e457984d64524750916d22c245a489185790cba1bbaa84d03322b2049c81989e9231d42c690995532161534e4bf81daa95342f4aa9986ea92b03ac23198310baa538403687112709520e67d80af132e548cc268031086253c2831c5d300d914ce2999062a4bb10e414e521da4ba0a6a868d15d1f3e448c785916d243a458a4dbc9b721254316a228374a16b42f485a90d1218950a62ea973328a91ae635c8aa8a69f5e8c59346b99922321464c8c7b0d714c7601b95ad09824d3cb3c529f8d5a1a2a4afc74b09fa257a180c3012e051a7e29c869f2e694a3e4268949060d256e4ad9174942f45948ad912322c2285c8a44edba9063b6a49fd3b9144a24fa3b4c27b0ed148d6c1c843ca45b292c9dc82508ba317441de512981c6513285dc43b05393dbe0868a7a9ea73d4c7b7413d827a260a68dd0df12dd293e1218345069a04d4213970f2bb20b94205829d0b6a152c1908a4f0cdd342ea54825705be0a4a565c5b504be0a6253dd79714f62b2c1e18a88921f40045e488eb17961d0cbc38d0b091e243cbcb4d0bb03e342c1e28d1b178534d69179235244e48b425884cd1a693df624284870e565a0a79fcfd7021a3cfa52bd77914ae0d2a702ca7314ca0f4452c4ac1950e052c538490f8e865ec47028821121e2b02104c2090e6e1222316c42f0c5a121226ec4dd247d221e7be91ab205246c47d49093036a44a4aac88869fff25848ba45679f4240848b99179108e45da1f8d6512355045e0ce856d0c02001c053839d21be119408b98230c1a11a422d85e308420fc416f832f21d2159c29d900504ce410c7ff4267a0965c8c133854aa087114c80091bb205e12fc8e1503fa05246c48d58961097e2faa802c7112d8a5fba1f8c39d2de23c0c1a5853b08760fc27ffd17f204245e425f923e87e30fc49d48b9f17222e74341917e943f03e4314848892c346c437491aa814f090c0ce80a709c310ec14b43b39f5a46ec84b8f19143e4652130d1c3213a466c78f8a1f1f6504e67628f77205e409450f8ffa814f0674234828b05ca045c23298231ffe093c00484210c02183422d80070ada0e641a584a912c2152cb8e825b04c2029c98e813909c2))) (q (ReplayFast.packedGroup 6 0x429c7c68d21216119ce4bf81428c571f6c1c68e7e8c2b3e2408695851f9d182e84290b12b0a581a130c23304c117666798cfe83b71b9c0ed41c58e7e0712162c2c5134515e616689c281fb03f4a49454987c61d3226ec74130c5132697a9242882b080c92643018bb20c021bbc2351ca90db611990da85ff0e34a3942d18466518a130c62b2eb508e611a8e3a8413411483341db8aae27720e2c48f13a5066619092148327184c30a87bc827b158c4ec41178c62029e218844e814321f436794c32c39027e0cc85312741015602a8505282a18343a5895f0a125474a74820d03fe5f3c04f80a1271a5f249b781d90a76447c5ca8be917a22c0c53f8be717ca168c3a392dc8143015430685052a3a027c00386090e961c2c49e86cb0da253a4a0a81ff12be5f3c0fe85490a12178c0508469086a10ec22d969f2b9616641ce826506ca2f340e28029076609849b892df0d7212c463f8e292fed028602a85052a3a027c00386090e961c2c49e86cb0da253a4a0a81ff12be5f3c0fe81fb041a1524284860d0bc602841ce80a704ca1bf2053c37b2196545c19881d9014e10e421797230d72045cac140a7800e10f4ae5859b0d724fdc08b83a6814319cc1bb82652195027e02a80070c121d2c282870b127a1b2c36894e9282a07fc4af97cf03fa07ec10685492a3a14242ff860d0bc625bc2da809f014211a421a845b0b32121c145825b179a029c61795d90fb62af4be080b7138d029e6e486b91556459a050c5b50bc6001c21e80a10b2e10bc1bd833b065e56f40ec813d014e118c9688117959225145d496d9079a5af2053c53b11962f6c53f848f17cd02862da829b04b6487204fc055000e18243a585050e1624f42da8549282a07ec2ff896f0d961b44a7481ff12be5f3c106951d0a121834ae1837b013e11a421a845b0b32093c12d8bcd00524b7c63d8bbf21660ecc13084bf09621bbc0868faa813f16d421e8597052d015602a809f0142029c2b7938d2be1029e0508055013e398c5e39369014e15b4234843508b6585c1d6860f1efa00a4b73937125be129452593a9300a0e741b286d9038a440c8638f810dd22efc03d8aac814f028402a809f1cc62f1c9b4843d241a108c053837b073a045c9d497231e06557c17e934717c64e8467d8ea5082a42d41cf82d11ab9045e62993712b060f3cb498c3b18662c4461a87430d061322053c34d2a32292c9d08c532b060f3ca548c328143015404f8e63178e60c49b4845f0a26141c27d846508d6129421e80a10ade414cbe49813075a5ca4307931f2b46005421982092efa0d3c36c81db20020cbc6c340a18142292c9d496c72e450286a389370813f01549b48007058618043058117013e0284829938d0492029c21d845b0472064c26e936905fe0db226ed7792c6a0d1a0c9c21f2722064c395981c84734da416180a7087610d4124823905fe0db4bbc84a9068d0db6003836d028a0cd43e8963f11c2456a1b6d0430acd0bfe9b4890b063219c419a88e10ace407cbc1916928822bac560423984920b0c9b48007043e4e44c1188f329a64a84394833500e243144708578814f029c00390cb21a2238488f90df306a0cd41b940a1813e4da408b860b0c0201542f18007069a0d1491681350952065417280a1086a10ec210845b2d3e3df410f9391299e6024a6982ff0e565364470978316da5f9c54a91ef08f647b2050d369022e0d14254860b00aa48b404f82c30141065606d970e8143543cc3d911e813f182c300805526d2117c232846b013e414c05080a7927e48d2050c1170586001c86590d111c2437c874409f88d611942839369022e182c1618055000e0d341a2922d05ca109c69a809f05521efa04fc2c32ba2543c4fc88e080ab4da40538bc700aa15bc8298245075a5ca430785d3032a5b9c25280a105220cec197828b121624e404f84692f2e07742b3853b2c820db481f409fa0a6242c5e3856f075a183c2e996e7094a60c42f1846f087a0764059823901d6027c2194239a6d2001c0d3821f311a54d489d9509143e3e0411c86e919b6348c69d87e11add08e68c4902d1052454a050c0a7178e01542b783ad0c1e174c0ca96e7094a5ca482980a108d210d421d979704724da426e86d912160cd4abc853b2f0630bc53b44dd83b642cc26e8bc122fe45e4258917689bb0db48ad97211f8d0db65968a7a84732f1c2b783ad0c1e174cb73824520a64da4003821f29ee23cca69836712d60cd411c8dc92f063a84552413d827a2ca211cd5d90c3a30ba09ecc6f1f02318c642944b193102860538bc700aa15bc1d6860f0ba60654b7384a5048a414cc1893690bc611bc09e8441013e0284213906703b240045a484dd22f104f60ca80a700aa15bc30785d3178e0eb4b7384a5048a414c9b48007043e4e4455194f7311a1ca450f813d2c5610e414693b7266e18746e49781216646c46fb88fa832b029c02a856f0c1e174c8298bc730624da4289850709f61194252819507320cec19786a324f608247188e1f263e59047c0419588d6144c02a856f014e2f1cc189369032a1a8c93d8db51c323624acc8abc832b029c5e384fb094a11ac23285070a2601542b7860f0ba65ca4829983126d2001c36c819508720a6c1b681db04722f048bf83b1b09e45ba11cd0d11f8e5c845a2910283b740048ad917f2e42) (q (ReplayFast.packedGroup 6 0x45bc1d3943c92bf50a4b0b49298aba5812490c72f0e4e59aa48fd481079e0f345fc490f9df2426c2a79098858b1714162490ba096152a47dc6372db5238e43696192dc922e68c79127229a15e48c64887840e050c07c4849a2f246fc8de91530af244b2158c2b105cd1f764bb98268f471184a99428980f60a243d181808da73fc483281b324651aee3a68b908d473c147868f1f0af23c2234ed17d1bd64492339d3231c3d194612b94c68c57554c8ff90bd2742353a09ec5ff02790abebe295d281ff194431582af0c3a03fc34686f90dfe15ac00385ff027a152c72882968ca30abc0588bc726ae18ae15780548c3b0cf402a4603990e31b4644869d18ed180623c8490855f02c407f85bb0c020a5c19d892f2b4e10f4b7c85fd0c0a001c1cd832f067a514cc2b8ddd299a03ac4b296850042129c27d82ae8c0303fc2dd8593887a01bca6644af800e00c433980dc85eb0bd48c44369af223c3a17ad43d212d05fe25d84af237103fe1b4817f0ad603fc058800705ea377c494860130d10bd621e817f06d21bfc37c87050ad6001c199868d1f9a165c2c9858f07c60bd21b4c0ff02fe02c46e7417f80aa03fe07f817f0c4e15ac00389430cd6191c21e8e9104d61cd41bc816d117109ae9b4839c82ff03fc19e98570b6219244e4986b124a5aa207fc6050c0610e4a2980ff0c06191c32485b10ac618d41bd80b1000e17f44e49369073a0f9c86f92471d0e44740fd82072b0e4d44351833b02fe118c99b8bc12a6505fead4845f0a3103fe301843928a6180c2b185b1000e1924323861d0a9602c412780090c6a0dec31580ff0ca20e741b49247223a1a8c19d817f2cda52d20bfc145000e158c36986bb0162178c213961d005226540bf8b912e4209aa0bfd53f14f623ac5e5807b02fd1a8e00386d30d7619b405885e32632604c9c680171c7e5874351931f13291a8e5e095d922e245cc89297210929194632486470c3a16c41cb946f30f252940fc8e672c3918ae12780090b62001c9c9826d06d2491c00f8021291e03ac88e86d32eee14546fd461d849e00242ea85cf06d25292301c6a3293a10f431586a326d20e7421e80070bfa180c86f861d0e9e0bd418e94370ca118760039369073a180c2fe90df0d460f9c1a7843d08460dec05885e3268e5b142cb8f030c4e2724c09938d006611bc9d9874f0a323774225866d223a083435d81d9132a40047bc87dd2e7e02dc5818be517d252c403d861c8fbb4a0c79f89208d47514c0039369073a180c2fe90df07ce10f4351831d063250dc3a784fb222d1a8e351843d0c560d2a30ec61d17291a8e21e80b130260054a66462b8942533230ecc4b189a446c623460b8d4207d2300c3e32c02398a2b3c56b123d151e00a802108610df6b298afe86575f2c5ae42e1a35a424c141916284d7296c54b8a75153e5b3c54942538c0e0672058c60d016104e621a8486822f45848918ea10fb903de013832b058102c609c80b1022e42ec47d81390162221c003811704a609ac4c2866b0cce238c3348d0b04e6181c2b582c301ee11ac170846327ce33e4305861d2a1d03de47d8887000e04e4058811704a609ac4c2866b0686342c30380f704e6199c33588e306fa0b941a1814507d219e4161925d29e2102cb4d986b0a2618ac35197212f062f245e588eb091e33ca1becabd14f6428a135c5b504b60a52129c1390162221c003826b130a19ac1a186670cca180408b8253084e12841be95d101b2151c138829286fb573c138840a84d73bfc4434117910e15ac09c80b104d60df408b846905ca0aac15486070842001c2b38a4b1dfe2614332866b25262384bc197e722b50df63488eff2c9a0df41a14117827209ac443856b0d223bfc058964d06860df433388e3000e181c161922d10925c1c0b5819501ee045a424c139110e15ac30380b1245a09ac3488eff2c9a0d0c1be866711c6159c4708efb17225f9c06d978286fb4e2c1fc8849094207ec90f426b910e181c2b380b1027215ac1be846908421a4477f964d0cce1a7c1a1826b1216238484490e322d23c2cbc190ea92174e2c21390bf02b9159e77f937286fb02c409c88870ad60b0c348964d0d3e077c470950e8163221c1a0824904860b8c19b82df0c0204e4303856b000e1a4477f957126e6412c485845b08ca58fc0ee80b10a76159c1be845322d102c600383f92f5a07e40fd81fd04d6050c0588031086a01c2485c8fb05be221c2b5860704863bfc9b995710682092419b8139121624e4aaf843c921715ac348904b1dfe4dccab8869f04d62384c058ea12bae30a247dc1df0273221c303819d08b615ac21d843508d2119409c475f89d62a0a09cc6910cce55c426f833f30460ccc19e837b05864da47be92df0a760ecc47d8139205261043af4139921604e42478b4d247613ac5ef490b97e62f9c2758bf691f73814a208a8714fa508454043b3876646aa479c1270cc1232e39e94fc910f181c02a487d876e3a6c6d047e1958a46aa3e8d10322fd1efe8d984b5237d1d36475807b14f50bd617a839c8c2b5bd41a641179722428c77090b10c2a432207bc50702b2056c950821f1b6211bc08b80f7309910be21795ca8dfb1dcc00680828ddf2dac5ba848f14d11b666a98ae1091e35b2315d0ab0fb62af45a782111ed62f2c47587432e7a0e343158cfc8d47) (ReplayFast.packedGroup 6 0x17ca64bc08f0fb21dfc455948b01860f2c6ff4c87823a10ec07f4c838ab218f4ba94b5b812259fca3b94668e0f18f45ad45438e0e150a4aac72912a931e6b75839c98df02c41774c69840a573237dc7010df659cc2de4c2f8e021becc3597aa985308640884bf387ce0cfc806819e97c7016c13b84ce97bf0a445dc45f18ab617c23dfc24311c105fec37817f0f7d2eae8b58f9f294645725d3ca4b22624dc25d2c03f2aee2ea257bc03f00723aaa4e4c55f2aea08fa444d55b28ee37fa083c1eb020e0702426c0290a76223a2b3c7050acd17ee3a485650df217ec3238ea32f5518be84392b321c116ce0c593ec86170c2c0e4856f2e96093400a85b3087a165c956861d0c5e569c49795cf0cef5314219462fa55a15bc003862f2abe1754b6990528c5f4ab42cb8347063a0db4aaf461d8c624eca2d9c1c90b1a4dcc18581c90ade1634ba583e90c4e1924beb89c886170724145936f01fd07260e490dd0ade2e8400389490d1a18bc44441c98392014c027856f000e16cc0cf861d06160d1cb0b868d1292575230ec1c900a616cc0cf833700a916ce2b7832f13c60c2a0e4c56f000e604c0e485b30e6a1cc44a48ba10d1a0c8433b861d1b5a57d41a345b38ade0724c098983063e15bc0e485d51306066c9cf90530042001c90a85b3125d00762b78007271a012c00e8af70dda175405186d10332510c220846b04c221320ccc25904b606642a5401d8ade2e84b36801d023a1104235949c909b260c77b8308803b15bc5d0966d0096183c00e8d2708d607f4426988d08812e86313972895ef510c235856f000e2bdc4a4868d29d12bde025966d060e607477b8440911f223c57b46c58c6e1b12268c65d024e41ba1d5c2170d2a0e346f84191871a1d0c34a861901c608541f081650a1e28a4a6d8821104a20743d0886d03ee22340c09513012e134409583ab00e601e40c8488f974e4da45d08bab28422e9243bc5bb30ad07b634a86c10936544c435886d10ee223c0f693ae82bf034c0af47f387c60f9c47042a78b8a0a9a0f7c1ef1c651bce3a086f28a57155c3f887f3024222ac29588c50bde2f0e2ce86848e131d243f4870897730a340cf4ba9807e08f2431c2fd1d49133e01c93148893172426785af10c611224f1c2df0c3a4dbc4f18ba3823a03fa4f1c2df0c3a4dbc07f82df0c3a604c00b961d065e15bcb0b939f271a503a30ecba305220cec19e832f13c618725d1c28b0522175416f92d530e6080c497968a84e35634bee8270969b554c8c54a57aaa6463a4e9c1f909c925c601b900292d745547848285210d221e101888692833e1475582851f5d22263a585050c124a1a3d1d7ed231918ae4b5927124a241448eb9147080e1734a71430581024e5c9ea4235846a0ffc182811b29325d8c147833b06620e6c444811d0ac6257c08d846908c6034ca2184392a66590499b430587fe08d408d94992ec60a3c19d827306620e6c444811b0092034cbbc94432932418489880070166040c21d843913861e8c9fa872712820c1431589d292831ca49fe488981e622246eb96ac87ff046c11a83ff067611a423183991282497a1ffc11b073608d402480c90446047c07883772e5e52643f7944301a603541cc833b12e2001c52b9131052e165c018813724be001c02480b308ba119ca2883fe93bb0af415c85dd2d450fc696b909a846b08d41f8811b08d60354a4c846901a60a4413983990736510c1a58563023a2774ab681d92002560a1f8c11b046a0a4414782732e5e0d2c06780c9000e040c21d843913864c5c018814107e22d325b6c0070e965f525a6c3692f8a0abca084b498446507a4e7c9cf08652d1623484670e1d08d6a21823487e34024764805b07e108d611a8b2d81a641a24eed8312c2e17421f8cffd2a4e3b2211ac11b019e032405983f1052e5cbca4c976313c608d41cd8399023a088c3f78971023e301cb2a8e910a6e60c44ab823913ba0504a9c93f50e4e138c22b83ffa5be0ffc4e9491f923e352c1e98bd687ff2714a65943528422e841ff8c8e95d71a0c4c34995932a46b24f1c3f1069526568498f15081a464218fc027063e58724b4c99512d22f0c1e08bce92d30f1c1e68d108c075b8cc1889e287e3046c1f882e3065e0a2c2b79077073609cc06984691112526442c846b12d260d4a21900087e3046c121832f29322cb442c906107360a2c081860308ba119c069870f15d631fc8008bc111d60fc421a93df286a1a0ca108c8e965b090c14580f311125ab4398968a8c070cbc121839b0732046c145827301a652641db896918fe510c8008bc111d650d4c1a9811284213ec3014969abfe25a2575d17521ca3c348bf917b20424a6c01b8e6892d3040c4b44acb8dd2390c8e24ac5a37a1b9c8df4ac1ac060eda555d4b3191d2a960d98fe69547155c2a791c28a4314a429085f694ef384c21942558b0209524b8d49912e1295eb8197851c9d293e2ad94071af9278618f94ee93bb001c898895720c20c7caa849d3993a321464b951f174918ae31590bd1ea6563ca93805d221d270e85c9354934708c40378030908b1db442245d1800e17424cacc8317460f0c63c4985879a0f045dc497785ba3dfa351c6a31e3925be6f9896b92d649bc2ab926c92d7153c2a8927092d33c34872805b22de3c3472b917a92174afc4854963a116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c38585db2d0a14ec52183332c921f6ca8a42b38a0a2b2c320899b08de10d4210941503fa02840fd81f92a3a142411982b3063e129c0ae803100e209641318c7911c2545218fd41503f20c7a4cdc50929c2028cbae80eb0e22273c21e46418a0a1d2c30485092ac62b2c21d80ff162e1b44b39928b06da1904970950529c252dc93f8ea306991906282843b162e265c05784631336190218fc027063e4e7cb0e4b3199e6604a565c7ef15952c5e37698169597538408d4ac59e3604348d6461d887a1874b6242ff99222ca46428c6319360bfc64a4a3f962e2c5458c8b1f15ea262c58849f9ac9633ec301847293cb002cb53497d93822556bb280b0847b00e411e8b510f86123cb85487d812200d408682672d75213618b9158899f0a1402e8039099e08f46868d25145608543e187432b82622a424c5550c7a4af46e647d197be19323a6d28f1306096c1b64735821a5afa399d1d524de5a3c827472d821a39a235dc1dd1099075e10181fd03ad0c0e0ee888e84cf20dc3ab805d08f628fc21541c5840e0dd491b40fb8092099c07d89a902b903ee0ac81cd038e074c19a833b04ce0d04003827500921aec6d3828d087603ec6ae870f038903ee0ac81cd038e09d4024897d01f6253418141c597be0a342b485b5038a457400e916c85435f945658ac4838b4e2c42c9061000e0714065803102da372482a82a108a60f045d542a1a24a45bc8bf917909760a820e2d38b10b2001c05980cb006201a40b681c501f2420cbd487352f72582a0e2cabd1b922d3c39f85ed038a114c8be46bb84ea071c0e68049000e056406580311eea1aec19d8c268d7709d40e381cd0092001c0ac80cb00623dd4133833b03a61cb422e86ba8e5b11b414d936e82db05b41b846bb84ea071c0e68049000e056406589e500611a8e296824704d9114ebc090c6838b08542ec81c5285a4154c2f8baa81f73dd407d8dd71305099e12182668763156408a438388ce45e2133c4530092001c16e833b04960cd41c1826701b60ec48ad8f0b0e661aea229c049000e0b7419d824b066a0e0c13380db07620d0439682e308a61a8c39988eb17221d341c48f091e0a0e8468c473385c60d0419d8335070601244aa80cd25251a8e06d80490166057448993b90e65114e36f8049000e0b7419d824b066a0e0c13380db07621cb46f0853d0d462e44229874d1e351a8e003872d0676092c19a83830a7a0b8ca72453da772377cbb943fba2422e72133d2bf04ce27e21d8c3fb07f214dc0fd926a87074da406d833504960cec1a0872d05ba0b8c16183830e1e119c23097e30fa223848ad912322d645248ae9165096a15e21c1c04907620e0c8ad8f0b02ba04cc6c586ba8763001c02480b3076221f448580210a7a23849ee873287630b0c351846708c25f8c3e883b1183e285a1d8cb310dce0ec2351c2c300921a8cbbc817f08ba1f4459886e72fb51a8e35188491c861aec8be43fb87f65eb419a87292e692cc68db84b50962463423391bc93cb01a421e47339e1a456c8bd917f050e1ab462c8c3b153a4a6c3a3942f1d12305c9f38c428e5b090c19d833505ba0b8c02480cd0e5a19345c29293294a189c9c9472d833e10ec3264275816630743998de70e5a118459882a31c4609d42358e1f1c8a38547018e411c5615741d086e70fad1cce11b8925183a554c711472d983a388c13a8c750e5a379c7228e3909762792396ce390166307415182750e661cb419d870b1c322cc400483e507ce391470a8e031c3e0d441d086e919e131d6492833b2141307639681ff2d81306e21d829a84eb0d0413a4bf380120f941f383e31c2a387c1a8980d183909d613a8d29067e00241f383e31c32379c71e8d89168e31d213acd2907ce0ce439983e50e5a0fa41f1843b067e2fcc13a8ddf2b5638647018e151c3e0e8460d4d29867e00241278292977311a407f4bab9a520e1c6784a49a12e3eb416a91bc8d175d8c058431d824e0c2e0db94bc803b15a411784130cf2456c345801d023a2ee40cf934d1b4e4cfc9e38015203e0d1c7cf831d283206cc2a5830b14922eaa00ec68b0ad200742de468b9e16157425a84c10976459480f91671b4e5f8cbc18df6803b3c2c14690e300b609cc8ad91630076157470d96792ba620ac41a883102065e0c08781090f9e1e743ba8895010637ec8a48335203e56e400e916b0dce1a2c6f5944d0a4a535a00ec01d08c6538421c93b69bf7456c33c865d1bd61b9c02a916a9bef09cc14696a700b6438a39bc7370e561cd432392a285f7036c17d4485a5f60244aae4301890a0c042434df1a4c649c425c90509bd715743444aa5954a41426d0c20f04262c9a6c3c31d0d3d35762b180b12e9616ec02a4a9195222a4cbf383c30a1229d26a7c65b2c711d763a2838b0eb934d634a930a9a4f02cc17745b38e8e0f6c1c086972a7a245a0bdc165041e13b42d9814b02f5184e30992c49a47292c2c682509a43016c08197609a231b9c94f4d0baec64dba0abc28102ad1b1e2af8039050208fa23ed3d52b2e5554aa7847d2b610c3e1ee822d061e540c34b87bd10021b1c3924903821a240a67fc87103ee555c2634a2b8aaa0a14515930883c7155451581e299fb1e0c9834cf9821a22fcafe9880849308bc125824905561b24a904cf3802e32ae4f198849943046c05845f38ab2) (ReplayFast.packedGroup 6 0x4cec11a408f811e02ec16f83058522090c2b7832f1956278c055895f28aa24bc1dd42df852244ba05dc08f05be25f4897408f8176023c115cca126dd023e4be8317011e0cf412183ff000a0c5c05d830512fa0cbcaa3822a81770c5c047833d05c602ec4e083ff8cba470a18bc29f058627048bd84692691023e047830592fa45ea047c005065e023c05d897d1f8206cc650822b86763e7444740bb865e0b8c4e09154811f001401b833d024e0e8418b87f50fe21e6c3ec9375011e02ec0aa81b708d225f42328ff4817711a4232845b1fd612fc7f6408f8f061e6c11580370366023c9c080bb029e14a4039876285bf0b7c598426180ba0c120cbc55104c1001619d8005032e40c2130c6e9097609820cbc3ff067a0cec0cb80ff1baa08d20cbc3ff067a065c11a84692675065e1ff828b0736090c0cb832f067a0cec0e4846900aa3e7449782430c0a17f4b4290211d8a3ddc7b7902887ff0ffc07f80b126dd0ffe9c6811a832f0ffc002833b0af210ec828819701fd15e619d800507fe321c21d905087ff0cec00283ff190e40c21ffc41307fe03fc81843ff882640c40cbc56905220674b9b4005867a0cec8198557032e0ffc37387d7133a010400292f10a390016002833b2051001619e833b20661f5c4ce80410aae106431a833d067640cc1ff87d7133a010400281970aae0cbc415882f0eae325c4ec87d7067a0cec81983ff0dce1f444ce89a1096a104c2f380050bc60a442b48a250b7a4ee42c58a910af256d480b4a91a63e4094803968d1fe5276631e84132a0d26862ab868927a64de24cec33b13391f5e19d87d7133b00147bb48f199f6265c6d691068faf1f5c19d8ec48faf0cec81185e7000a0cf419d903307fe1b9c2f184590e1e046c81481dd021a14ec54447d1867a0cec819832f1521179e002833d067640cc1ff86e7032e179c81990290aae3ddc96788af0f0655fc76245e78676409a002c8f108ce001419e833b20660ffc0cb832f0bce2b2480e86e70aae19f480990112cfe22bc41988d11d85179e4788505067a0cec81983ff032e0cbc2f382dd201e407433ec6e70aae17146ff88a7259204844ec45f787421f5a2f3c005067a0cec81983ff0dce065c2ab832f15ce17dc45788330bce413c4688ed48bcf065c19e833b2066155c1ff86e70bee22a43ad832f0fa2149432e90390bce18f433e85a48fa3155c2fb88ad112a26844ce85e326021a142cf859d181a1f446544ae78bc616fc2e185c520ba4164809863d014656fcb258ca9023a4f6c94e844091e3001419d88f10b86409a478c33d067640cc19788f11523197480e48f1832e0cf419d90330aae0ffc37385f7115a225447885e30e1e0b744d0899d000a4c043428a9108d92b261489342952327043268ca90b3a40ba478c33d000a0cec81983ff032e0cbc80786e70aae17146ff88a7259204844ec88f1206d276632e8e0a91e31f5c1d0901c8af3406425d9010800b0cec197901d067a118422e833b306a178c19e84610e1e1174052833b20660ffc3738197193a15e400282dd2022320c80a45e7a06a320c81c4005867a0cec81983ff0dce065c2ab865d0af21a2446288c9115614842fb85230bce41b480d904f13620b7400295e48bcf0a449a1900e87ff0cec8104309ae7e2a242768aec832f0cec0cb902084c31a249e988f0832f0b0c0cb936f067a0cec81986e705ae0cbc80e8f77204608b432e9291205e3b1401d85e7136240b423089d9204d065e19e833b20661b9c16b8a9105860cbc139828b0522091c6ea901d1d8a40bc7bb900707fe08b432e80a30b0254141308ac92046119c0e896770612065c42c4ac98076179c74a4a91867627e681082cd201d179e20185570bce59ec41588310f7a22545e149d98b8658ca4e7d07d0235271679c82cd1e0d266e76b8f271ee620a47a847f98fce1fe49944969831652324a6c27b200d21f602e887c8b9f152c49e85cf0e1901fe01a814f0f2e1e543bf876d010a01fc139800b26de0b0c05d42c58ab60b1245dc00504811bf60218e012a961bf43e54023a6664f8a00ac02300291d3613a894c8def1d3c96c46ed8336362a36ec2732e651ae61398eda8a8b153c2a242d185a258c2349c273245910c61f1979c802b00542184643800e4a3a320c00729a5182e2af8bfc8a671b744e2442785ae378a1b6c56b2da50c7e282982a85670bbc56582e4841b090c1cc98a283eb16e44ec40a1841e08441098a6480571d2cab18acb00561cbcb358054805750540fd81f9041a1414a8e874b0c12142456585d50466178c05082bb0dda33ecb0e89f90e22109c385802b03ea14ec91f41f58d722b2463f8d1512d22514247861728765eba015c6792c3a009c2538509084e33ec2ea82bb0e221bb4a8e874b159608cc2f1831f18fe34544b486170056123c29986430d1a22ec2a588d703ea182c34987db256900ae2848c7f0cf2587401380170baa0aec11982b300561a3454889490e990c7e15d8233063e5c84abc8d1b21910c7eb90867904660acc346854b03ea1a4c7368ae685671bdc53240a1a82a07e43a586410c12558c050845b087a163c1b682b30cea4e7a159c6092ac61d2c32080a108b610f42c78463015e50540fc850516f6601c5a940a1a82a07f4282951d0e961904284956315961754050899b08de04e415982bd2fd6)) (q (ReplayFast.packedGroup 6 0x12c00285a9006e0cbc19e9159024e08b420187a90eaa02243bb876705164ab44d1834f06220e7c4bb828b2abd1dde055833d23851d9e3b380ab067a00142d4803723621ddc3e890f48f530cf42d4805b21ea02ac087843d05160cf4a758461237d1d9e19e808f2389043e047833d238a001419e810f0ece06cc7d98005021e1d9c0db833d0f511d9e19e917e821f0cf48bf833d021e1d9c3d4c467237d1d9e055808f0c9a0cec1b387670b520cf408d92b915091d9e19e80ab0eee46c2087c33d0156023c19d84e90dd61c3c3b3810f03ba19343bb8bf6821f023c19e84e90e1e16a4055833b06f619343bb8bf7165a036c9b7839b0732043a3bbc63d2385043e5788d491af6343c08796dc8ecf0cf48d845a9867a3c7a15fc63d006e02cc03a85510dce134425f82bf02425a3c1cf83a10a52125e457885b092d14a628e85ef058616fc2e1964b227e11848a142bf8c7a214c24b4075824e18f437380370aa204240878075029e05c403d8073057e226c453888b25850afe32e8127045a1b9c2a881212d1e5a241ee83a1074607dc3d487ff057e17bc45688a9112a1d6c34285a92a050afe29485c30ece1d5203ac1090cba049c116863d0dce00dc2a887930f2e1e543cd812111561d6c466968f0bde1a141ee83a507420e8c29185290b86170435286a92586224c03a87770ea9041623880370aa21b9cb07890d05ae222443c8e65239e49548a081270cba44347f982bf0fea1fc4090879b0f06204c45588c5029e030406183d707b21474342817102ea041404683a50e8e18dc3529364857f02bcb479689073e0d3c16082bf04861c0a43cc63d301e55ea399cf39118a2324455851d0bde0b0c16b89c50a4614a475980a32bc91ade8ea865d0dce39c42ab82d72af61df43c087850242225445887332d121a14962851d074a1a5c3a186b70b82584a3ebc2cd0742026c153478facf620d43ba882b0f9e160413f805b2c3e50e46fc952522520202248c09d2cf620b442a80450fa2124424b963701ca1e3a0e7d175000a1304b3d8831112a20d43ce882b02420cbc0e7914e8fa309fcb5b47638982073a396c72d036e06cc7fb472d9fb606d491e46898dce197434488c50e5a23223a4c22d0ec518ae32e822d000a06dc047833d015625bc3158f4d1e923d447a78eb308c218f437385811e8e101c2e187bd114e17ba315c65d000a049c0db808f067a02ac4b781a7065e0cec01b805b0e9249a49368aa508c2160413f92510c56101c16e80a32a0a579408196ba8e9300140db8e23011e0cf4055896f034e0cbc19d86e70af2499c7f28461249e101c2e185f7228a0b740519505046a577c4e7852d0a5e14c438882bf073e36b439989330242160c46292451cbe29dc93045798dce1974093822d036e160413f87490af2495c2309249080e170c3b1cdf5078e4c023a4c6e70c7a4b0c44d889f0e5b0484455968f078e1472009c79d0f0a053c009807301791a768e681b31f851a062bd95408b1706d40db82891f9e3f747ed89df1f6902ae21c80aa851300f414440aba6d202aa080d14f225646bc33e91b0815708bc19782910ad202ac025933f019a04042de93b90b121a02080c2910ad202ac99f9341011e0014197833d067608bc82b85b10876242c9b486350586036c2c590010d3a04022c5d5ff0c6a0b0cc1a84610b1613048c6914d0cfa449a2c5d18f234e471402285c30be5136e475814b200102ae21d80aa851300dc0228eb28157136c04780ab0b160ea423b847109f610fc08e82910b3608dc1bd93690511179e0b28d008513069c050872d05122c546198c4b2bc243da144c5e70e922ddc1448d628e931d741ff8695104a357c4d38d648e5b2b84a208adb159e5e9c53445e79a7234cc5af96091a75162e26d833d000a023c14880ab06f611dc82b814b023a166c27d9369034e28fc2c58b8916ce2df44c58b808b1702842c58b6316c22da49f786951b7e21e22c5c75d0d2a29ac5bf86833085136e0478291015604742cd823706f6514c1d4847709f64da426d858b173a28fc5c98b99173e2bac5cb458b8b162c145f78a872f0e0a222c5c58b14b229f45448a8115d62a0a2c5c58b17a62f64b048afe8b17594c3ae98430d2a1a0c5f844db97a22fa45f28b952ca61a543ae41a59d3a237cb6f40aba6d202ac2b48291011e0cbc1178ddf144a16f4c0193b908ee5e5428984fb073a4aac923820726da10bc95883b681570a4404781a5002e02ac2c5428982ca0a220d2c2030ad20a4404781a50a7214fc4df848b0c4a16f20d2c2910ad2023c23b847109b6080c11795cb137e377cb01832f257e069400c858b85d64d320d2d453034915e67ef81b324250ffe1098dee860b1b9c2ab89da839f1574093865d1ce9040645c916e811f255419e810126de0c140478005065e3c7c7828f0d1e120e84b4787f50f0611a475582cb039d040619e810112aa15bcb9b80fe845719741dc408f8456046c04743b9925259e2047c08f01fd0b7e0d98e1e8457023c19e938d020303fc05dc1010469023e234822b05160e6c16f829f011e001401b832f067a0cec05d8f9d0486119429d888f00aa57642cd8635125e0ee418b8bc10e921c2a18bd17f1f421cb487242df85be08ae9c6822a85bf023c0028037067a0a2c18284690176015431a8f9722664364396912a8177) (q (ReplayFast.packedGroup 6 0x59c00180831e1d00f62e18407045a1974295968e8027004400980ab2315004e0558467237500460558011002645ec00280ab03663eba009c011021e00141978551002600f40d986e700fe402c22c808b1f7a3ab47dd863d0d6d022e21a8005021e197409386e7036615447d284050afe1d242e18fa680ff00140d98eb3065e3edc19d904d1c46004c08785510156023c19e84710af23f7c7ca863d05161a245c784d70a261874be7403d8022004c8b7810f0aa202ac002803d1d623f5c7ea803708b218f41448fd309b24bea01ec10f01560014197803d051201fc045863d007a15448bc8459062d022e9178459244d01fe21a85c3080e154403f8f211e7a3cec116865d260501fe04885c3080e00f42a880772396488411681270cba483a03bc63d021a371a009c0ab011e001419d872d0026486c7ed8f4308b200f4369922b051204340488483017d004e002808f03663ec2008c105090202ac0088faf0156023c002803d00263dc4942928d021a116493e8091017a10d43be826724e5004e00280ab120e043c197837b0dce0b5c2d4801300fe022c3be87810f0a048444a88b100ee184c28e408b85ae02ac56280c080ef155c373865d0d0a1eec1ee83a52d1201dc34b83d92d42205431f88ad0a3901fe8f2845923b901de32e87bb074a0f74b4486850d2e1d14b504013a4ea116494040118902043c002832f06f6154424b803d00261b9c16b85a9011a21e4362822d024e19743dd83a3074a0f74290801101161d9c03f835d00ee07cc352810b0d0a1f4cb224077800a043c3dd83dd0746049c01e837b108220f43ce87f7103222540a783d9122201da1aec5510c761aa4ab9851c82171b9c3dd83dd0746197409385510e421a5c34d835d0ef61a1440e88cd119e231c3cd88190eb6053c1ec8a230b4901fe0ba810b00fd07ce01e85b303e605c4392814f104e1e5c40983f707b11d9e2bd85c1260116cea6093652aaa10d446c4521800a043c37382d70f760e9432e822d007a15446e8877d0f021e1444a8799102a22c434283d90a42147435286a907d618dc2d946c5a3c211648ed45b387ba048400281272d120e8c0a78755069e05c40ba805b00ae0e749b2828b11fd02362d482d70dce00f42a889090ece049c32e87930d0a1eec1ee83a5011a0e8c2d98dd10faa5912046c6e705ae1eec1d283dd0aa2197401e87930d0a049c04686c50b660f6440896448f775cecb4746c587b6023400885510dce197401e87930d0a1aa43528127045a0b5c1d285b32c8a1fd43f8852b0f3622ac291814f0a3a1b1440e8a228f270b5c46688cf11921e0c40c88ab018603041ec851d01161d1c31e93fe8b670b5c373803d0d4a1aa43c9814f0f2e1dfc40988ab01820f6428e86370b651e4e16b81630f26085410b8ddb01811e4e16b81810f3e1dec446808b0c6e603c6e847679e4a116479140778aa21974b44868502c61aa4ab040138026023c78e4013811e23948d78005007a023c197810d0026479c22c91df012202f43be8267086a4762009c10d000a043c047837b024e01fc00991a508b246f2009c17502e2049c116803d0aa2101c0488013017a22943be81210eaa5a3cb44805b00ae01dc1ee83a303ee1ffc1b195030d3616aa24bc08f1f62239c197876708b23efc7f784971d751d9e08784810dce154419787671d723adc756863d080e170c116865d0bde229c3de857f086a3ad23b3c8e71f52043c24086e70aa20cbc31e84971f761ade2e185ef114e1d5c6c884351f71125e31e8005006e120408780751cd2125c161936f05163e4224bc6e70c7a125c28e44818156023c00284811d623f6c7ec8fd7006e11647ea82891fa64bf426cc8a70eae364421a8fd0890302ac0478005007a1204920923d1e861164919828924560434060809109071df4133843524491206240845922f11206002803d015612049188f412452043404880bd0efa099c21a92228903043c2ab8005007a02ac197843520b60a2418b863d1e7a472c9139221045a049c32e8480862f5c846e391728513023c19e82c326de0a2c78694e5062e45d2082c105051112062e180910afe004c3dd4289800a0cbc8e481271f9e02ac90c808f24363ce4144810f087a484c31e810d1cd24404145806f0b2e09bc1a796450fea1e0cbb6957a820b0014144808f067a02ac4b7810f065e08bc0828fb71fca3acc7f38dbb1fc61b9cb078fe108e2135c21e8fdf0c7a01d4adb84d92b6a39a401380210a7214fc2988f952eb20a2c13784810a26491a082c005021e02ac047832f067a0cec082899b24d2475c2388127051225bc21e925b021a1adc24181551b8a1e4c1e496908907388c6f884d7094a56dc29f802709064aea35bce232c1e498c26b84a52b6e14fc013848308ad0416002833d0156043c197833b06f604147398f4f0d6e49622d4c2d70b86024496294771ba1041616b808f067a02ac4b780050512043c3738889275a388c1978471087a11dc0828f4b1e0e3fcc26b848389061454a7d410f867a043c8c7833d22fe0cf4002808f015616a4087896f0ece5bb441a87851f6606cc8e282d72af646c23b3c08f067a02ac087896f000a0cbc8ac81270ece463c185917e8ecf023c19e80ab021e25bc2d4876710561ea6468918e8ecf043c19e8767231d1dde14594ea8ecf0484055810f087a) (ReplayFast.packedGroup 6 0x260858e190006030c0858e190012093c1f383e3052e0e72085c10b1c7a030e21d80c282170dec004824f0b36042c70a8167066e0a543f941678b36042c70a81671baa55bc71a80090b02030c72285510d5a353c25c88cd0f36387cad28db508ce117423487c082cf0dec004824f07ce0f8c13a8335052a1324639810f856631ba085c00904fa166c1bd824f07ce0d4408582751b6a0a6c6c4933b2b322a3a085c00906a23754004827d0b360dec12783e705362c346c440c38216388c00483e503fe08141f383e91c3e380cad08e2b01865154ab382bb057239046da85bf0a7e009c2ac82d7065a385408783511c32073c16b83e507c60cec4928de7174a293c1e894b2821f0b5c1f283e707c631ac63683c3078a2d6a061c3e907ca56847158e1f1c460024161816704ea36d40208091032e069c061877d0f0a1e0c090883711621f2c08783350006572470a8e191c820d442e19883258a38442658e452a8638d2087ce23124a043a0cbc16704ea065c19d825305dd065e70f816704ea38648508197066a5724a6e8bf2832f0024127829305de1834218416782ce069470c8dd51b1242840bb8196834b000c1298d271b65065e0048d8900b6387c71183e507c623ac30683b11c81059e06d8c688217042c0cb81a51c820754171816683ab387c6ea80031c320f941f383e31b1205dcab497a307da07546e4800905e6390470f83e503fe081416594df1b6a559457e41d587ca0fa459083c1166506960cb829f03fe08146d986730166075417281a4832f0a7c7118197124a19cc824419782160cd413a800907ca0f9c70f8db51c2a3904001933b05960e8470c8351016231aa085c29f0bc6065c13a929502160d0419a8e1f1c8a19f470a410b832e09d44928e230216379a0cbc5e3053e07fc102819705ce36cc89880b3039f07540d2c88f05be37520cbc0031baa387c70c81971c2a55bc15183371c6a4eb47224197853e178c70f93591c46156400483e507ce0e841a8812718d60c4418582eb0fe238e43ec84610fae38aa0b3d33b0161043e4938de68217283c6da4105824e053a060c5c50be502f62c6976a815708c44a186270d3e3ca2049c747299100b6016802102b22662047c6ad050e4f52046c6050a85022e07c848680ff3ec408691ae80eb0f7c34b96a080bf047458d403d8806017493240138ab20c2a002c04509820ee2001c08f000a0cbc19e837b0156043c0018df3002600f48a7837b065e0014055810f0006023c19e8df3002600f402f80450dce1304b768831112a37ac293929903c1017e1bd80050156043c001808f067a37cc009803d065e452a01ed6ed1062225441a879d105604844168763120a130432e8deb0dc2551439e81212d121a5cad981631052083cb4781890ec6100c02f8f41007a06041d7879f0d02527a02fc8292b66083c090968f03125a2432e8127045a13040228403007a0ebc2e287bd00be06942bd880c80bf015c0498754807b1a5c1ef8163024e08b402284031016203c40487fb11ae07dc44996372dbe039c2bd86370b820bdc30f40138156023c19e80031be60014b768831112a20ac090810f098201142098403065e0cec0098e5d239a396c72c8f43208e049c414865d2d1e55141078171034e37ac1cf873d007a162c02f913d05ba5414b2582350a5e577a02fc33d065e001404780030826043c00991cd1052100c02280ab1be65bb44158e5d1cb23d0c09381212d1e0cec823820f02e2130441888950cba37acaa2873d106a5a2492086610d2e062411681cf092216740c9936500be0c3a01ec1892a6e23bcc3b88ed1aee015c0fb40138156023c19e80031be60014b768831112a20d43ce882b0242043c260804508260cbc3b195b923d23c9c7248013036e06bc34e91e70f1e118487c87770879004eb768831112a20d43ce882b02421d8c260804513d24b9c09191e3002613cc8f34013898227a409186e9032e21fc32a8011899612aa001c011011e0cf400184e90e1e043c00284bf01560cbc00986e9036e19346b78d7123823c748ab85a1006e1342009c011011e45f2008c003021e1b940088013011e0cf4274870f021e001425f80ab0c9a53946b74013821e1b94047833d09d21c3c00284bf01560cec1bd81b717d60774c11845d01a64dbc64e864d15c60e6c1668d6f1a7635c43a18219122e536ca168cdb0e223552008c10f00061b942ab8005097e02ac047832f002206dc00981270cba134447b80371e923d3c31e873280270cbc8a64011a432472432e88f7118a232409088ab2d1e0e7c372855709d2484c236863d126a17bc16185c519f644e2001c01100060e0c8b7400380260044047800308ce46f4233832f22a6119c087833d168a02cc01e82c305ba19f4896403d80ea023c055864d021e001419e936f073602ec01e40758c7a46aa01ec6e712022bc46548d49079a46ac03a8f188007000c737808f24d20cbc8e98f4d067a1c3c08780130022012c05980ab000a0cec21e846d24ae029415f81a70c56445414585972d6a4ab44d1839713c2136a001c08f231a004448684610026043c002832f06f64534b4c91830dce170c32e8407045a14acb44803d074a0e8c1cf83dd0aa217dc29488a7115e22b441b87bd0ee622542be85810af6397c34286a90b3e2244392881b1002134c1b195033106)))) (q (q (ReplayFast.packedGroup 6 0x223c96f82ff061a052c9a741a9884217e423940298a0a1d2c014802b0e1a1b34368964b220900a608b841f2886001c284850527e21d2c0d482f30e1a17fc2348519005207ec447829304a25e84b288a8b18e64df2179c1a9022e023420f80070a1214149f883810da21b3c49e9131111e0a4c6918c0517fe300460483c307cd06a604685050e9606a4386868d05e506a620f8007127a16340468381022e4fc485d8ba6822f023433c841f000e142428293f10e964dbc1a0833700061a34a0a843b03f207ecb9884350352103ca3c870d2f7a0dd4004859904b62f3417b845d022e4ed43ed8b4f29ca31fca1d83c70e862d546778a470409045e6e4811722be458423d9162881f0bcc14d43ed923a0fb481584b12065102e6e48bbb1579100eb4195ca811b100c21d808c88071414387944300a90fe6acf8039292d0fb648e84b3097e46e21f4d0330d5a40ba1f3c4ed22f1002600485ce87cb002461743e38012159a1efc0090bf50f6600486fa87830024ba643b980124a2a1dbc0091c6d0ed6004871a87630024be743af80125f320e5c00903950e8e00497d687430024b954383801230921c0c00912410dfe00485d686fb00242ed4269801209a21b8c0091ee90d8e004858e86bb0024a7d434b80125d7a196c00930d50bf6004987c848f002437a4233801219ba105c00925d1066e00487388333002410540698012071c9fd81cd00d104ce099840f014608cc77f8dd32c960af414e8247048a286c1da8199053504ce0048d990cca199c2b2964d1ba63bfc19680a303360b7420586150092036cbaa8131026603dc93f82fd0e72145c105419b8012028cb258e7729aa07e4101819b2e9a18544b6942b2a090cbe6b38d6f1a6e547c5f3432d8aca028c1968eff1ba636642de82bd0cce19946ee432d8876036c2b293410146159477f86151b3216f402484a10d9261c40cf432ba04245e48b78e8d21150c9635288fa862f017408a430fa7360024319866c861b3fec812902f1d8a075426743018012391c16042f78a764a5444742f38012290a172cbc1111e0b7e6f68aaa8597253476242bf9e3a05dc81842b9a1320b4c8e042b7861a59c2159c821103a1fec40397a506c50a8e346868f0a950a560589422851700641929292851323a429d830281830104060427d912a22ac182427588c2424211ccfa3036645ba11ad3a9047208d4143827b21e108e69d48ef51e3609f411ac003301507fe16b92c483e71a2c73141e18696000c1a341dda9e2265c18041bb8c4a53c4bdd4173909251a46be40f7800e152c16086d501ed04d614693b8820313bc360818b0426209440f87b31036225c0df81c12816134c37981290bda35d2077c3db07c2330a06fc0d5045e012c4ab80f5068204d407980ef04065e6406f810122e9037e0fe80f500060fe4117804b12ae05640798203026a21640ee809d111e36840a280df023a02cc8ad8f0d1c3a07840c481bb0f561eb43bd881f02e62caca008b2683c307f407a800307f208bc025895702b203cc101813510b20774103811d18fa2c9463b929b06fe4a44146837118d507764478c7b282a532c2298aab2ea232020e7d1ad0afe464207ac2c3039e0774114822f0096255c07880f501e603bc08181e103e645d47869125253607fcac69171087a125422e917284530a3494841ffa2f64a6c001915b050e012c11786a312a249e4350843308ba45c4835916e83e707740e782c3009603cc0fe800307f208bc4ab81e10dda07ca0f0c20320c20c6c20a41dd839e0b0c07980ef04060784bcc8003276a073c02582c303ba08bc4ab94af04e603cc10181e101de5e641a08123020608a48be90e51e1a07fc02d91732ec211748b7422983fa073c161800307f203cc10181e101de5e641db81f381a607ca0ffc40721ca3c3481091250452016c01b807d01361d620f9d443178107760e7804b058603c407a81f3049a077421d81cf03c2000c1a381e10586073c001822f0096255c489820301de03d407881f3049a07742da84390b3603cc0fe8159026e5e641db83f903fe05fc230933716da2f02102c20519ea2d2c1c08b5e840b34145bb41f38a5a15d42b4938483c300240e7822f0096255c0a080ef01e20ddc161833701e6081c0fe81e103e6166c9488235122608e415c83f908764c7c06981ff83fe1184150870f1ae2341c69d8bc125822de20ffc2c3266e4edc4a2898518fd07ce0ee8e8283c3073c07882c3066e03d421c81dd267e14b421941dd801208d414d41cf80120b0c08e91312e4a073c6ef81dd052608d419982c3226203cc07781e083bb03cc161913101de07740f0c20320bd077607982c322625c940778415057203c406782b6839f0b0c89897250a6e03cc07781fd0406073c849909b213218f42a7979903ba008cbc7841483bb3b7484c80f101de040c8388e8f019e00dc1bb8ffa839f07540e78f1d05a63c320eac55b0aaa47020e7c2c322625c9429b81fd03aa07840e7805b03ba43ca0e7c1cf03a90786161810303e60784ac790ec83e70b4c01c82c32e4a14dc07980ef03fa080c081863d1d1e3bf4bcc917121ca008c749829c83c35c9429b81fd03bb008c929841483ab4704169917a839f040cbe841a58d5a40ca0cbc7c9112a353a0b3ce25126d042e20380912c19030e2ec832b16dd0286050978706f9) (q (ReplayFast.packedGroup 6 0x128e2af865b0e3a133446288cf10be1f3445d84a282af458c78a9029230a055c8d4450d81760a4a26fd13109b30b94a9f4307860e5062268c32103c1113e003844e899f1f242938760899312044c84497808638043e5879b0f86217c6ac8d5709de4b9a0f7c2c303dd12564d4970e858b46348a691870ab60b4c1628e97224e0e7cbb84491a35240a4a428dfd3031120e845916f20423b648bb440f8f5a103a226c44d2e390fc60da902883530fc4846918d007206a21f8c03b15860fc2136ce5104d90f7e0038942877f0bc41df894887731be437f83df077112067fd903105a6408203ac91100e907b648881ec886324449b2442f922251ea212c9112e3d1056488947c881f24443dc41f7922207da1f7c9110f210f9e4888724878f24444484381922222321b1d1632052073c78a91912a9a58bcad6435f86b64b94846435b808e010c81143258c7a00ec2a2430db0665994c1642ffa12646b48c88a2b1e290be6313869f0b22067a17bd5f70d0907160e2830701790bce2b2832d0a950b660d38150852b001c03442658ad61bfc2ff83630a9508962ae9679269620b4292889c83773794bc1916b1e164224bf8855b086e343402e915e833b090c173412b84321d72062c35f0e7a031208cc6ad0b4e5852079c19d05dd03be21c843b0376067a04ec09d198603bc112946e81db1f7496d409d81e6336404b8ab304321d1459c809d18220fdc03d88210f42505c669409d81da027408c40ed812e2acc10c8cd90e8a03cc07783f71042235c43687a104e62ce431a8cd307565b94c2c94170aa261d4aaa409d813a04ac2f1809701de0a5463180ed1566086466c874501e60fdc40f87e3103a20842dd8b3907b60394a2982f91762336c05b8265134a0b6466a829f264e334c65a81652e7104ae04b80ef052a318c559821919b21d1407983f7104221b42dd8b39304e514c17c8bb119b602dca8f8cd509f6515c0fc84e32e5a334a08cc0971566086466c874501e603bc1fb8825109e1e2c41088d704e62ce41ed8635135604643088625199e1444072891b022611fc03c807319a61a540b283ab30b233fc21285511d09046643b80ee81e72ce4077837b19b20efc1c6838f070e330c6088caf0ea259f450c96f903f6346a077ccd901e6330c08c80ef19b2335c59c80f319860bcc2d18c110256318c07691630732000c1ad8cae81df2ce404b8ab319ae03cc66182f30b36245c40e882101de33643a1809d091e18e466782f9297e336c6698e6b19a904ae59c812b012e2acc66b80f31986336410f8a29016208643a183bf2722036c283942d0e5611dc667854708421902095cbb102562ce417b8cdb19ae03cc66180971566245c41082f30b360be666c802911c6334a17bccd701e6330c04b8ab3122e207c44b881d043203bc66c874307a20bcc17b942d199e52fc6698cd50a1e1a541d584ef11f6513a17bc09715660f4410c874309f6099466a850d064a24aa179ccd701e6330c04b8ab3122e208446b8cd90e866164669412b81e6330c66c8119871a2ce2079ccd71672025c5598cd919a625ecb8a8c1081db0f3c1e68cdb0a122ec204bd763011b025c04687ef1821023609580ed012e03cc3a383eb0236447c05981190a122fd44e6808d09d20f34a018e4b1042062c46b8d692f36357a16dc0f5023d04661f5811b0166447c069808d2e0a084c08c8b730a3e2dda08cd403103e1f8c41088d70f42084c08c8d631ae2505c2f6951f05b635a414294bf2ff6185c6a941198e8e168cc2c8a331aca1c7c2f689ca81e704ac08e80ed07d62dd466b8217071203cc11182f3023235b441080b30e8a21b446b9443280a0cbc27d93f50e4e3584c2c95130b361264471845d09bd0bce1f784dd079a35bc2848be682571fbc63140978fde025a08bc3eb18f60f345e24097822e047466b827319b2025c2d0859d2ec6318c076811d19ae1d1c59c8217071a0fdc41089ab135e040ca218cdb0bda0f3c13293f50e56334c28788e3025610d430b8723199d099627484fb289e3352095c217071a0fdc410886d0f4220741ed869507560594a0b96e5111a19ec49b805d0d7e57aa04bcb3901da33641c6811d19ae1d1c10b83f71042235cc2c8096822f510c0768b3919b6045c08e8cd71692333c30b859b2ec6047466b80ed18c617b44614117871a3362076d3690fde330a04bc7ef19a50236111808d16922f6a046c08d26662ec2046c11d17ce185c2888b0317a2085c5f48745071a0f6c4ae895901da288c4108825103a1e8443688d70fce4f5c17c8be50d2a0eac0b298592a2624dca0b888d0aa21964aca812b006e172c04b94b8805310ec014860d0586023420f80070a0a4fc43a5868d093a51e438680090d9a045c0018337048650540fd81fd24d610bcc1e88e104ca1834239960305d5099622e9341142d045e014860d0a0a1d2c38686cd28f2001c046868d083e0024a2f951b27e20bcc28c843503fa045c17382c32b56254c132839d11c2457c8b591631e1645a4844863d14550bce014860d05dd06a62ad8e4c822f51e42cc8008805302340038029087625d4b574029886a023401483330a121414a218117005623c40d441178e961414a218007083e10d4046868d080600a419f8333282a07e49cf843b08420dec08b86790a124fc435d846908ba26a424e91310c86) (ReplayFast.packedGroup 6 0x99c8c2800321260ccc8a786631e2a567c2aa87c32df6217c103846708ba46ac6de919c84cf50f4001909284c70b846f4406580ca09261a091b080cb0cec8b1803b2cf220ac3e7806506a208c619a914e80cb46b403284392321016602c8003046101668c280592052013c1a091b1097612d48d591a9048f04dc25384ff02b901662cd8f15230a130425b91b123520cf4aee9163028214448a7819b00b20d448764231a30a3c5401d91630b3614448c28231205250f4849800322c6091c8d88337229e049c6d78f14848f1ab41124231a30a154c20d943d1062424c44a83350682453c8d8865d000637048b142079f5206cc8ba41b1818a15948c291a9096e0514849943d04e64cc49dc8c87040d03160a291b10362000c0628563040f12448ba40c5a36246a478a91850aba06c4001909306f6196c25b81290b3650f44db9321223209cc13b807b26620c549dc914f018a04741b28abe836346148d484b702523c544fd9162835f46b441991852cf63c520b7d2eb2361039e1bd82731e2a00dc0bb80e7053a424c0b791851d321f2c3b98439035756c48c8416f86f642ec073cf1502de43b48a78273051a46b40cd80e702ee00dc09381ab029e10d48c88d4d0ed61dc4090880306220e441e1917483571e543b68d4d030f10d48c840e784e605bc876828d0336453c1a98355024e08b41398435082646b478a8177006e0dec717814506c646442028d4d00ba1dac3b887550eae1e64401955502a6053c0738187035612cc8d5846708b23ea4048919c8357131c435887310ce0fbc10981b1072a1ab4261419ba35a3c540bb914f024e05148c285531b5e56cc25b983b236246a43348059069e066c18b919083374eccac695b50e2101668a78127230a36bc0bb9175097a00dc7178057029e1e64418967a80af05dc01b8127035e06ac0d980570ed61dc4090880306220e4ca13839080af020c042805700b210520b7d14f024e09cc1a88f15006e05dc02d859f11f905ae33495710a02129209dd835276205fa098c13102760cfc02a413b826252740f3413182620cfc05d41318236035419d846901a6012408e8e63087a5de419f817f012e0bc4b62823512c64da4af0406b895a263201ed42b0865001632d80048067098c124401d80d600744f88346803b00f42fa803306d600741468348803b0dac00e8131007a00cc2fa858d0b7a15a41a4413180d604742dd94190e9e02c4989403d887617d4035803d30e205bc09d827313e200cc319403d8aca17d40b5836b007a5774098828d015604d2098c56506d600cc2fa826701564ee201ec03d026215943a78134807b0dbc0cd858d04620bcc2ee837f02d60074035803d00620334a22403d86de066c2c6823105e6177400e803326c601ac103828d060d0076019806b0bea081c0fd858d007a16ec137836b068e08a480f9149024e16ec9b7915d1f3e407c00e916d048e575c50a915a868f1634035803d0b7609bc098c36b069e00cc2fa820703f642248a4843b22ba0d241238e091262459201ec5f50b1a00f42b18131265a10ec09a8273260904c6019806b0bea04c44f8836b068d099e1398632807b00f40ddc569026900f601e8131806617d41a6403d807a16342fa81fb0aca4cb434981bb282a04ca01ec5f5087600f41399800807b1634019806b0bea09bc996836b069100ce03585f5040e163431c941904de00cc9f4803d0492369a01ec06b0c7250642fa80330872081c0fd93e90e9a10ec01e931b0b1a01aca0c85f5040e4fa4137836f04624a9c4a3820a807b022405791611e1642248ae915f0072158420c95531056099cbdb40338c7200f42fa806b08761634137836b0262012402785631bca14c49d0854d00660d3c29e90a52152427c49884188a7b0904ac287c3238e280c8fb41318c7217d4035858d04de0dac118853c807b17d403581310c7210ec2c6826f06d608c401884390a7a02242a685310aca15a49d08f0b211245248af915d22da459401c8227025a12d401e4639851a17d4844827308764bfa319d08922ba575ca1e462b9ada34dc1c68b748c47011c972461f9b920b948ad43f187e23ea230ec5030c96533c52046138dca40b2308c7450e8235ea144c2ef051117ee4e994568bef5ae48dd45e7a052458c8d68f1523621ebc8d445db947234ec2f381668087010c16995da8bb321c41e3456785aa159a08bc1171289175e48f94ca8ba3158c81e45799de65a1a184d73f061213c43af41e78162079c2e542bb891e35520f3c0ff08ca54742eb845b0ada02c4003843b125e17f43a7945730ae10d40f381f90c4615e4b8d82ba8af31744172917522f645c489291730af23c322ebc0ff0ada02c45d085cf0876615a2e7c0b10b97373c02a45b388f6030a2d4d779095207822d3ce7728ca07d22d0d4f12705167e3e781211b26535a2cec74f26250c8e19181e08b3314cc85688ea8b2302dc5de458f8ab60b545d2458b9b1a55520b9c28502e515e66c8847b136620ea020c0410076011c7544567821a156c5d48d0d0f96002c67e45478982462a2a1d1c50d5a4702295d0291e2a46c48d6919102ee00dc2a893988a5310ec0cf437382ca5bba12fc25f06e5097612e816c8a4341d47138cac8a3f588c97e42ed81620bb228bc551050a1bf2288d1ad050e3c52287cc3f1862310c58994211881))) (q (ReplayFast.packedGroup 6 0x48c8a7814f22ea06cc0db8fa92356015c2338351033643b2070d029013346b48498555044e609478a919100ba101401b80c5093238bcacf899507f21f0c3e587c5042a05240b887570ee61d6c3aa847d01c20264048841482a746b40628f15026e054c8499825007207bc8b18263230a10d48c8822b045b1ab4b7041ef82a6424c0f7804900a24614710958483df0cfc8d891ad02a6424c2aa9825018a04dc08c8f15066205748ba914f0a12567c32e87c9112a57d40f786850a0625820f7c68326d2314a0d5cf15235a424cacf87c50eb61f2c3b987c30eae155401c8227304a031424c8e2f2322073c4ca840527aa5554acb87bd08fa1a94354861b0b861724217415380060d0408c80c522c606c40a981aa836346c402780c5086a461425d82472355054e1a091b10cba08b48d686ad0a22154402780c5026e3c548c881cf080a023ca5688a1112a1a148ba89610dce56dc8d7919d1b4617348954119823240a40a991ad02aa06c400184350682458c0e791b1066a14443568a1d0cba453a0d8c1192052054c8d680c5026e424cc1281b122c607bc115d5dd236107be2aa80c51e2a1b1c35687c9112a55140d541b1823240a40a9815500a2031409b833f236205748ba8509189a2584373945c82ab05548d6415382a63c5408c90290876461401d81b1068246c419a819322ea453c8d786e7045506c617b91848327369c9c68ca082a73c5408c90290876461401d833f067646c48498e79106a1f340a9917528622214a1e8e0f1f5244ac99882c329c22b2c43141758a1204c20a9cf15230a00ec8d7930f22e9046678a815302ee458c0018f1502a605dc8b18175212610ec8c2943d2662046484993bf1c1d05d678a815302ee458c0ba8171018a126471791ad0006424c0c981b10f3246440e7959f132a28843e187572a9e5554a8980e510de21cc3c483ef024a044a0d8c4352c49055602c962482a7031478a803702aa1e640a98127035712a48a74157a36210d4001843b22c646b428886ad0a55055678a80371062064c0aa88170f36054c0a88127229e0cdc8d8917502ae06dc0d991ab08ce3ea20c9c8310f923c5484981932b3e0b820c9ce792309055641887711e2a00dc0aa91b102ae10d4001919122c635341704157acf246120aac8310ee20314334833d0ae605540ab826f030f1a44add897307b1055e19e91631e2a10ec21a91ad1a9a46420aacf15006e05148d5815507e2055c20b918482af0cf48b1843b26de608c2888b9482ab15cc9c6933f268245d48d782c3066e1bac0db895b07ad04665d19344818b46a478a81572362196c0d590930072157c08c9029025212e406287c30f961f2442f879b106622542d781552fbe13bc8d59679230a119422c8467086a10ec8d7919d1c66073c50540c5823240a40d5909302ae46c470080c53049046678a81ab212606c48d6959f036246b40ab91b123523c543e187cb10660464b0d91848233217c09081872352055c0d581b10232609478a9093007246c432d84090662453c7089627032646ac8598dcb1ab24674372845b235d064e198914f06f660948d690930abe089c23291af22ea521437383a50c161aa421a883f05fe064c38b418782ae06ac0d891ad2362424c2af8f1522c6098c36391850f8a1d6c0478186823360948d691b12126157c78a8039044e196c2048e2f0b02016c0f7833122c61b1c35681190f8627240c9873f0f9e1ef412a86bf0bca0d5c21741ef80b616048d890930abe00e4113865b0812453cacf812d0f861d543e781210f7a0224b2c96270b7e0a94178839f058244aa0d8c1ab2126055c8d891a90876461425a81b1266250f20d8c1ab02ae46a48d8843b230a12d48498307051e383c0d8811d012e4d146ef82f103dd0c1e8c284b505ef424cbdb943c83634614849943d1c1e5edc07f93be822f045c63d41ab82ae46c40d59029036246a48c284b500b246b419d91631e2a00ec32d8439232259e4990882b106a04843ba8a011c2208c20d8c1ab205246a40ab91b10cb63c5421d91ad086a464417b91af08ca45d44b0833b0362458a17bd175086a464421d91ad2352055c8d8865b1e2a1b9c0d8800322c506c62a886ad05ee023a0d5c1570356031621d80c48357055c0a280030bcd055e8d48f15035606c48b18157068240a425b84b3230a46ac21d846708ca116428884351f5246bc8ce83632322024424d95ad108a620a0abc1b123525edc0ab9029060e10ec7c943079e2a424c01c97b722c646b41319185086a464419c914f10f65b8418883f882af3c54849803903625edc8b1814502ee055c21d91ad12321f2c3b995b1030d06c60d591a91e2a0cfc81484b7025212cc8c291ab0876119c19991ad1f52000c1038e21229e424cc129309045a492c3e187cb0f0655f422c919c835706ac183833f2052000cc12843b03610c1e0d591a91e2a458cbdb851104f60d0421d90ed205246140bb833704e615cc9dc83412052458c8a786631b520d3c73e89d4835746a478a81ab20520cfc8b18307087646b421a91910682424c14e80390aaa0ce4625914f07f208fc188c3871c190c1e8c2943d0682424a137d185235a016413141aba35204a478a803704de458c0bb81530f2a1db40d591ad1b5e56c40c39184835710e40d58f1484df46a4133918504de0b8621d91ac84df) (q (ReplayFast.packedGroup 6 0xb7eb868bf485b7510c08d80d3019e0b04839811d2ec6034c29a9063159608a49c694990d62169c1728439266d0b0608e97631b9d0ae61729582854b3bfc996428b9f1e0a0c1408ebc84df15ac1b6860e84cf1b0c2a04249994e099c6548b2b193e092464587532a3a4e4427484fb1932223c651814b09361a0c2624249993e092459542679656327c9f88ca719160926a108c9882b30e0c13640e7a8c25b44a0640c7a386151c817409f823a017c61c8b9b2ea2316a034c0cb00920cc40e681d30a321ca4a8e80c701f6001c0e393fb06e224ec1ce84e103a654740e685190e5201241988007038e4fec1b8893b073a09cc0ac80690e560cfc063826706f610f42da85b9049207340e985190e52012400381c727f60dc449d872b002a4a7439d951d01f614240a282a12b06039c2ed817f2742027c29f87eb05f644c4638845281cf07340e985190e52012400381c727f60dc449d872b002a4a7439d951d01f614240a282a12b06176c0bf93a1013e14fc3f582fb2262323c0738452818f001c0e981c7039a031c9b5833f27f601a40c383712edd099e0e981c72a5a2ee2131c0071a3607eca2b42598a7e4dfc1bf42559a9a4e5cacb407d806a05dc0d9807d0ee21dbc3cc877f15f5092601882591305011e01d80471db9091e76e8f0f1e32381c7624231b0422b02062c0b3018908ae2588496805b4d7416f4019803200b2103c03b0fa1023e2a8808e83ff1d1c30840df804e0a2a010c0df01f50056010801483df0df42a541ed862a5a5a0e7c4eb03d906f62b283e48067000c01941b18cbe11220d7c007121506ae0728d50811b0764046419badae2e420cbc9c71f3d061e05d839c82bf12243989412820f4da402b818702be2e740838b1d1896052c61d818718b21d1ca219415153a07e42478c5118860594a5f848d18ae23840c584ed2dd6308c99a415f830e31644c0821f2722141c39594ed311a029c621848f02be2a720c9c43930fd061ea298b9d1896061c27884ed18ba194c62b418798962e7458e8981030e06140c4818b185a315c36d84fb09ca515ca8e845103f630ec3298c5d2d9e0dec4708319255d061e6258b9d163a064c62b84fb2a3a30ec0c3865318b9064e6258b9d163a052c08e8a9d0422064c62e860527e200a42828c3b075211b4059843f037a1eac43a88bd28361c4c61692392a36302a0c9cb9d163a064c9b48c3a8327062c0c38c4a820f31745ce8c5900ae30eca3088250f662c741e8821303262a742478c43297e314462b816509de041c2004193832613c4625419398760f44a3088250f662c7462592f92ded061ea3083d129121e9a0b8c2db023505be5628fae82cf3e9c7558faf1f4a3ecc4a085512b2e4b2c6c84157843208545b241558b6241fa0a9c5c30b15022e003808a8083010474f8ee3006a3e2a09ac2c32b0902b610c8118815302a4056819882331d041fa86f081cf4f2c0b340e1857245ea062c14509d206d41814099ae3a121c334866b110d01960cb8e0080b3011c20e405780ca10ec8c2805700b2627c8494065813201640328057053a0cfc19891b1026a453a04cc05900ae09cc21a8f9280b301941a08059013210e40d88154813301648c28065068246c4001916300ae3c548c88099051a43b43b48230813301941a091b100b2461478a800322c6015c13991ad039e1ab49c3405980b201941a091b10006458c8ba8f15087610d4233846508b246b48c88fa9235e46742a7808f0b86511c0ff4065818a40a402b80e12052031402c805704e6000c849806508b2467404c91b10cd256ec23391af1f52081c2c740998006424c78a803700ae09cc06284991c5e157c70087c30f8a1d5c3ad843b235a10d48c881ab02e20fe2032d0290006424c02b8273230a019474c87cb106605bc8c2805704e63a643e388ab018a016433495bb1b3246bc8ba86df05a659fcada919c80cb40a4001962502ae026202cc0650006031402c902900ae03868b184a901cd019602b806502320a72032c05900ae09cc03291853076099a032c0652362016481491ab0666453c8ba8127036e10ec849902900ae09cc8d68555086a0384971406580ca015c13980592052424c70087c50eb61f0c3ab855f235612fc78a8037018a12647178153232210ec8d681ab0a2e05c6b70954f2aaa565c32c86570d52544c30b85d882a710d4032c059205246ac25f805704e6294a02cd1ab00ae019402c829d067e0cc48d8914f0cba06ac21a91850976055202cc065235a031409b8f1500b210d48c88341236215449cd86550006458c356808f114222547ff8684826b19740d5406580ae16ec8d585b9023204d412490ed0876461402b859b04e63c5425d8064823310ecac58057818a046402b843b230a054c0b891ab097656bc8d8417182e211ac02b815302e2064c21d811b01fe5edc7c94171830e015c0b88a24830f054c9d080c482e305c40a9805708760314bf1963a82e3031408e815300ae10ec19d8da701f603bc7f982ea82a7015c21d918502320314814983b098246c43348565030d015e02b815302af3c548d690932b3e1f2c21a81ae82a7015c8d6843500b1015e0a991ad02323c540708157067a015c143916282af40a408c91b102ae1c5202bc11902a6038478a91ad232240a401b80c51c5e0cf48b181771a9a1dc4aee84a90f32) (ReplayFast.packedGroup 6 0x2dd42658d61012e006c56f82191bde208446b886d0f421d14a8981652dca0eacc2c817d0aa2355c4309596812f07acbb180e90a1203a410d80d30172140c4c9809704922dd469b8217000e35bc26e881d0fce051c68f89d70032056c6a880f90896057a0a3c21b0a06025c178861d0952548a074c0b904922dd469b8217012e0bc45f394431ade137440e880728b6347c07489971b5503a605c809704922f9ca218d6f1a6e2dd410b84dd103a201ca2d95ef1a3d02e6a7994431ace2f9c0c58d3704920f3404b8b75042e0f845168d6f065e137407384ef0172209440e944f0f661f9c16793c128da051c085816101d207da0f5c221011a05c4bb18c9882f305c4124401b83d62f9c0bc801a83d72b7c1c482190a1235bc3a083f710421e8403d94171ac105e61c48adf043202dc0f5874107a25b54412881f1036225c0bc8d51297e359c07384ef0d8226b40f3417987125b5403d83db060e05e200dc38900361e2441183ff1ad9006e56f82190036027403d8c2901ca3544a788423071235841298d6c83d72b7c6b780b7193218340598505005211da0d5cd37065e30a4a5f81aa8037038c00d41e583ca5c5469b41e583ca07ac56f80e3013a03946a894a71a3e531c12793e7053e08745f383c305ee0accbbd8d6c843b0bec284821d1ade34dc3a083c505660fca17fc8210ff6209456f821907b6090c15b82ff1a060c0c0fb830782ca3582181c0e301ca02743288d5085ff20843fd96fd2a050ade0c4818b1a3e359c4cf8dad056e340a17dc37b271618aa17bcb75071a35b2043c74107b66164b7283ab0d2a1544acb857f0cf6226c3ad87570f7a021c459861b07cd0b86b238b2883cf039cbcf84cd289d03fe0f3808d0d16172c01480fe85bf4e8cac142db9ff60a1481741e781fe0234232949d0052079a141c48f265505463ce8151008a041414184b722a201143ce810502a2053c0918283098257748ac42c1800e0552141c283066e0a0c022879d029e048caee82830f3a054425b87cd0666425474c8f1705024592158c47b08850a0e3ce815109520514209931e80e30d0c257822900e102c62dd808d000e02c42da8dcf0bfe0a8a13acaff2a1a2bd202fcb1b1892041c02f8dc3050630e202fc107184209d458d8c492e922e6ca248c2104ea30e458d8c490d06017c62a8987189d017e13a805f15362c6c10a8c4929ea051468442759636312413a8c39020e0a0ea108c4e84eb316c2848275173509e6b68841084eb31249f88b1b18b6041cba48dc31841017e02f93691871027e046817080bf312413a8c21013e017c61597270e4e5c5a02fc107013e142462d868300be0fac6f08217078a39b434a8c4e84eb041c04f850918b61a0c02f83eb1bc2085cb6e409f820e0faca21809e84a7085c8668dee848f5fa478d4239847218d4377848f0db20e34695423995c229a41c68ace82eb15941ec82a4818b0b9c03ad45302ea16ec001811d0b3608e464380c50876091c24a80eb283254fc03a9369073a0b9418c81e0848f10ec6438003018a08e4a29817508e2265c3f493690e9e1bdc50c92ef09b108e6302859b04721c220bacc870b39031689888e9058603142ce9630818b1884bf0407584720ccc0ba85bb0c6a1594062837b048e55c41af953f04a64234811914d23a2463478793f321ce41e45268a07020e1cf437187c30b8201d42cf4253ab0a426c2f985c304e9091e11c8333018a091c9b4832b000e16ec129857917220ac40aa8669061a5782129d8a5066616ec1ce8b8506f1091e31783a727e6142c1239339024e0c2c7038559213508e6062897282eb03144b980c50aca0cfc001957111d2015ca9f81752b0a426c84a8ffb1f0a156425b800e82eb23a484690231f4608e48c68f0f25da5564abd40c581fe1194129843b011a02c400184691f5e564c8bd80c5037240bc0ba888e84a746ec78c8057086e4654003845b04a6468443e84691f59094e13983b9190e07ca07fc08d01fd030e55e8b4f091e030a007d6ed106a1e140d98dd1001e4f82107c63d00ad0766141803926122f8c13c87c3070e5dd209ecec109823bc2098cb01179e2f84a108bdc811b5d8c0464095a8660b92046c13d05be047408d8469087a118c04a8535178e023414e856f2e86567204ac2df023a60c409e8095075a15b421e81d908d604c20ecc0950e4e4fd204ac11d05be2f1cc1881d90ada5c3404a820f08c65b9a107c13d026210f204ad70d027a07642b6856f011a0b7c08e8dcf178e178c42b809483b3047416f8bc70c1e174c107973703b1083e27d96e683b304f4b34811d05be183c2e9808d1b9e2f1c2f1970d012904c61119276812b047423780b301a604ec04b82f10d72083c083408da88653cc001813d012a5c34c029763027a094c08d8469087a118c05980bb00065c3409882c1012a040c0ec808d05e25b14a0e41d9823a14d45e398310bc65d0c53b810703b2083e6248b95189a2c546238c050e86083c7b0408daec604740988bc704a615b4252808c85835d8c08e813d0a6a0b6c160843c85b704742b6846908b61194a07860285835d8c08e9831044652fc01e4095aec604742749831027a088c9fa811b0e56118c2348095007a10f2129c2c10e0a2fd209ed44305b6047409e80bb1cc60354129846508b64b8209ec2c1000e04741db868d0279))))) (q (q (q (ReplayFast.packedGroup 6 0x2a600181de814b0d6c12040798d9e0682038c559001d01b6087807480d7000c07f82ee80631594003806b087201b421d8079014a19ac03880a9067e00c406b88872e8a122a018c06b01520e6c19f828f00e2159401880070b7610e403c80a50d1a19ac333853f29e216d421d80b1017e03240ee968509bd03269b180f305a20b9a05fc68d29e209cc00a80fd06c21cac10081fb0a32560c73b87eb08c20bb417240a98152001c21c807901b20322005c00b017d0366b3a93fb2e8a0052064c0a900e21594018800700d610e403c80a50d1a19ac333853f29e210ec05880c901b204cc08740d9806201ac0588439087601e4a788565000e029429f86670cd61a3403880a905ce03260ee9685092a3e6c0ef84d8815301c42b2800700d610e403c80a50d1a1852038c5650062001c035843900f20294346866b0a7e59d403680b1051a0a44121824506825dcc0ee88870132412c245872b2e1202a403880dd08c26292054c1dd252a4e4430f40a5889a07d203cc07900d60324058819c80f34da421d806b0b7602c42b280a9014a01e402b40a58196141c284846d0d22374c6d8845680f3159403585bb016210ec0548031092a0364064843b00d616ec05880310aca01e423685050a261a441be9711018601ac058806d087611b428285650d2210e41398633051e4ddc07c40798aca01ac2dd80b100da10ec05480d90b6a09cc018800708c20294151874b04b20e641869305047201e2052c56500d616ec058806d087602a4052846101b209cc6e984572a460ae2054c47708e2141427d85130a2a1a446e9845701520df4b8890d481b3032403585b500da10ec2dd8439016200c42b2828d048a0d0419b8939035e036407c932f021211dc2828513075d0426052844081f311b499b850505c90366283850906ce34242368dd32c59032621d806b0162032406c80f9132e11c4b1885051ba503e606c80c900d616ec2b280f90d22144c1be40f985860364064806b0b6a10ec05885bb04e6001c2b286df0e0207bc12185bf03524e7206cc06b0b6a01b421d85bb016200c400380d908e203e408480db05520ab416e82a305260cfc139839b00ae120c8208bc914f6400426d848f02610426064806b016201b421d80d908e2028c01898a90b7609cc2b286790b3604243488dd30266592c1bd8291073653540508057090641042cc85d72e0a052cbc9813114fa123c5ea41098a0a032207cc06b016210ec06c8471019216ec0188007051e06ecb4d82570266142438081bd065a434c15a94b713525fe206cc0c900d616d421c8565274e118433588f10486043a064c06d087601ac21c80b1000e1594064847708da14fc333866b0146051cafd845709c6036410082032e262172076c8990c2e03e2036c43b0aca01b4334806b016203b408480c9033904262b2866900da01ac05884610b6a595a076c5652ae201ac058850508d901b633485652ae201ac018800700da10ec07690c31b2a07d2076c509135101b62b29571307a01ac0588501087611da035c06d0cd21594ab88439087603b400381092e3a1684225806a8213159403695710cd2001c1dc8439087603b47f980a312e605d46ef814308d901b621c843b01da001c2b2810902ea28946ef806d08da02bc0a181090549051e0ee849280db377c00383b90d1601b2084c0070b6204241dc868b0e6e19242fe82f28213042421d866b028e199c332819f1bba02f20a3c1090cd6199c32a843b067e051c0ad807500060b0c08795c701b613ec289859d0a2a4bdc1358159069e0e7c0af908d06b60b14a9f415f8c46561484383130fea20cc9af909a82b7042421d846d0cca19ac333843b01da064c6ee95fa828f001c08486650cd601d4001810f2b8e036449d826a821315941ef84550c9d03b60038565087204241dc850508da11dc05280ed144a377c0a140ed800e0ee407641098aca1a44b2682a50cce19941058109000603120a1c49d0e96100c22b40c581fe0312084c539033e0be45c281c4819316d488540318062042408d80c9087602c408e85652932510c5a487ef2ae21a446e9837d0cce144c2719662806303fc08e84390aca0ccc001833f000e10ecbb3803102ea4cb42c393b91bbe11dc23685890e46032422b893b073a08842a49571023e5cbca4c8db880630cfc0019767000e0ccc21c8565051e046cb97949901924c5c0188143288655c2084c11d02ea2fd421d8565054a1a44b26874f05f20cb207cc7430c8903a65af8b5707862c0a043d30d0481006e5ba809700f2017c00d810880f32dd407c824900f235b404b8adf04e628b451797151a6e252c1c68821104e21b446b8087012e2b7c69b894b104a1e2c36f80e917ce02dc0d5408780e6021c6b040799ade606c03c8d3681f303e4084d3691a6d03e617b8d6d16ea35841ed80e917ce025c3a280f9104220943fd88d7021261642cd82fe8213025c56f80e917ce084415b83991a06058c0f281f681f303a41ff8be681d314246b7936916ea35b46b08d37071a025c00d874115be08645168a2f125a208441387a110da235c05cc253282e017404340799ada2dd41c680570172359c04b8b7500362b7c10c8d6d1bde208446b886d0f4220943a283db145a28bc6b0951302ca5b941d5941730b2127c02e855100f20424acb81f7113606343aa40b99ada) (ReplayFast.packedGroup 6 0x25c010837b07a614cc2eb9705286a34d464440978042000c11180ff02e254fa049c11b0446008407f817101aa223a046c08d17b22c1c5fc8beb28422fc2046c08d0042046c11180ff01aa05c4647408d823602cc2748747011a13ec06a8b830a662452046c11b0166084c274802106f613ec06a8093104a1ecc04696f70382062c6b5408d879a5c144b48ca480c3457484682811e1d00f68bd82871e1900b6124806107a60f3c5ea40218236034c04f811d004206ec21e8b492765008604f804b01a602340ef822f044600f421e80310ad25cbc08f817112ae008409181e11226278425480d52522372413985b522ba407c716809716da00b44f440979e1a03d48f9403daf6a027c111809701a24cfc2968b490079025e111809f011a040cbda804b01aa025ca5785a8820700841e04097af6a027caef854d00960354a57944301a610e404681df00ae04740818e2d035a5c148f580970c7a0632081d3ab223e5fcc779981481eb348487d40d3813e342c04f8053011a077c117822300ae047408d8c1b03765cbc08f8171288603540698957004209244f082e52535027e04f829d0062046c06780d320e5027e04f822300461654a4c933304d2301c111811b2e5e0d2c0678950813f088cbb1809f011a077c14981712755027e046809f04a2088c0b89510813f046c04f8223009a16b423381a112f1027e08d809f0526077c470409f811a5d8c1288223013e10ec14c944301a605c45c5409f81a6510cbb181030062027c128822301ea0f040f784fb207503d604680f505262e2a0f7c3c106ba38b2081c08d04a2047414c90c100be023402b8103035a18f479a90fd2d7e47ea070caf506522c3a04fd76304a20a4c6028223013d004607f80e1238a39e441888950ac213a4150917d1bd65f7c0db830b0caa46dc43f8123002103862b08e0f000603fc1998031099203846ce8f0d05a6516418541eb82b2017a0f2c5232585056e00380c90fba056c9ad41c580d212520dec38927b106d62368a1308ed02e610b8def1042235c43687a1104e505c03d80b8836347048e186e5237506be8ae916922d60c9478541ada3fa484487f8f3704fe040c79b96bf21fd06ae9e4956a8353116484b41a18e5214620cec8391b21064e0bb92a8831b15647a0810322124f44b5f90b71b1e000c8f8417d8192508a0bad83509e64c7a0b3c43b02b1058e064931282bf09d451e83fa82b700c40acc0c90c990556064864e828f032430740f98d8623d2058c03f087a001c05883b8819303fc2fe86070192191c324800702aa03e41198031068903e62dd8da70745032601f80ff0b26067a01fc05708ca116c0468147293a02340a38605011a051c2b680ff03be1194a2b81fb019203e40ac85fd0d1600fc0ad936e82b31a2c04680ff1ba65934935815882b7098c0acc40b1e1503e62348eaa819310d4046846502b6051c07f81df314211a421d815902c60c2408680f9019242ec28740f98d1611a421a808d028e03fc0ef815f28ae058c0fc842101f239dc9ab4163811a051c0ac843502b617f4184810d01fe077cc5084690d1615b49b782632f063e942d98fa682bf0b94740415b811a051c21d892f0bf50566046868b08d2051c07f81df086a10ec2b684210bfa0564c0983b282b309cc1318159157a37243ed91f91e7d0566900920310fa3f2201fc147086a6284234843b0c6a03fc9928a4b020e00fc0b3810d152a2a5c9ca8a9e828f00a42e7413d827a051c13b8f0e828f04f413b824f279e5e2a09ec13d049e4d4c84e813d049e130499c413d827a3b8a0a1c4a929a24e6a031c063052d04c6341937a825b00c405d4129800623a2092c00322d503f609b830e81f3023407f8055293a41ca06ec54f257a17c206cc12d144d035e14e810680a301444fe977881230dd493594791ba501964608b2e80c700c42864061823a09245fb83cd1a9100fe21a8f1f007e11940308ec5097e3c62030c469007e3a9c06c855f047e1f0c41b80d708ca116c06e80f9012201847698ed11d9e3b2c26682b080c30244203855f047e1f2c3cd87c3106e089c07f812501fa3ccc6d28f571ec63d9c23d812925ce01940d884450eaa01840d686a70d56171c031843081fb211c78b40f99eba3b341158f5a81bb11a401f80d901ae119422d8f1301fe3c4404884991d4e157c11f87c9112a1f2c3cd87c3106e03747998da51da63d8c092847b088a110c29385c70b92134c343881b0d4e1aac1e340dd9d8a3a9c2af823f0f96220c0da8349095a132c27a40d9807e035c22d8ee71de2024406c843b1ddd03662328eed1d8212fc22d8ee71dd203fc2a88edf0d5a10d4772857f01b23a2c2d540d98afe11ec51d8a1c807f035c232845b01fe10ec21a803f1dbe3bbc7728ee91dce3bc477686ad0aa215fc048847b0b56226c41b844309961334afa8eea807f10d421d80d708ca116c07f803f01b23cac79a8f331e5a3cbc048847b10f61f0c41b844309961334afa8f3081b3035c21a843b08ca116c78f803f0abe08fc3e187c9106e225406c8f591eae3d54356809128d6148c29284471b8213ac34240d9807e157c11f87c3106e08b47af8f6d1eca024423d844309961334afa8f6881af116c23480ff1d723afc7548eaf1d6e157c21d8ebd086a1ab475a847b0eca08b2064c28b1f0d02fead784a90689)) (q (ReplayFast.packedGroup 6 0x470401891c5231a40c41bd80032136295413b90f3003a5b3416187a303da455c504806701d6072c00840ab810a4634055909b2ffa554a055c00300b5021602d8003213610ecbff81d5238240c478e803710f61f0c3e587c500ae1d5c3b9875b1b2e10d48cc405b803e3c748b580c900b60a1c13d91c1037643ca02dc0c922d6016c042815b010a40c478e8177006e10d48cc95b10ed61dc43ba87570f32229404791c5066e455c8be8057020a06cc6c881a71f6204248d24085a0623c740bb8037231a02ac41a8775010602140068193238a00c48e092f300fe41ec0a891b7027f069c14c95dc80b703248188f1d22d605dc01b82c302b2463405588350eea56c40419199001a016c0c990f3238a165c018857323824bcc83d91b70cd24eccaee94ff052604fcc1e96e31ba505660ac815b887647020acd0311e3a05dc01b8435233256c43b5876f0eae1dfc02b8d91234a117422c8fb100fe23e48de40c9a2d6426c06491c120623c740bb891905fe46643e58833086a02aa064cf1d206205dc01891c52a56017421c91988183554c8c640aba31a40c402292eb238a00c48e092f3083101d68e0805d231a00ec01891c50aba0454b538419106a1f3403a916b057e1b1c84d80fb00fd01d68c68003287d007e00f815880db361c470401f8192007c21d8477046601b4294819f02fa058c01885b700ea1d3c0ad84fb2562030425680ab0761030600f80c9018207e478040c1a8a605f49d580c11c5a5c120fcd453003e05f40af82750b22447a0cfc0c900da077a0b1c19f02c639f20cfc0c900da10ec0cf80c9003e0b0c03a92b1006243420cfc5b702fa238498d8d8707be4bda0b1c01f02ab000c17940c1a3d6007c0648635226a3f1406091f2803f056400f80c900d9040684d908b0dce427205ec0310699007e189807502fa067c18381011bba1d3c136801f02b202f40b181550192286418a945708da07e4b3084e30cea0b0218ad45302fa163427d8515076a0c9c160431388765d02188c0b702250bf637284bf05f907ae14e8a4b03d500be39e869506e6073c017986710d218dc8fa41d98aaa0762015c0c90055034e69880d282c7058c72940f9879603e2129c38d04a508c66d68230800f032400341f3819207ca179c2f305dd0c3e0648e628467032411942b98a5e0ae2185c0ff0ba10c260648bc6860f03245c2410181921fa207bc3d10201009e01380f6847b09dc11e43038962128a0e7c73d039d0c0602e9528857314fc15c42ff850a0fe217ec55b25da133ca044265898227aa058c6f90d1a099405842fb8192015217cc51308dd0bde064802b20a50bce07f81de85db117ca75843c85cb03246e742e18a120a6415b983505a3577418642cf82fe60d4afa82b729350b26c4a826905390b163189756834b00c414e4167858a40ba077cf03272503160d2901e80eb056407780c500e903be2dd80ee818b0564064942301de00c406285b7058210e415c40c58c4a00540b380c500064d8c191844e8443047410982530441062e47095cf03350316064823302b101b600185b7046600c403681e12fc218841ef80c50642189cad5406d800601b20b8c18b02f204b40738170846716dc164833b00da0cc4018806900920adcbbc823325ed0b26a2985bb0876067c2d8874f094227b2162d69d00ad0716be28082804300840e2410980420422137c02105c1030e01080c2800f001c1374099800e026215cc00708990ade010849484cb001c13240a180420282159c00727f5002600380088563001c6db40fb804203ea0e4c0210391029e00380a6855b001cbb9405580420152152c007143d0a8e0109440853300844d44293800e35fa145c0211f8d09fe01094b681d70084075427580424322135c007248d09a6010844084c70084a82425980422b1a12bc02131510916003897e847f008455e4239800e18a2119c00712c908be003893c845b00842fc422b804229a2113c02114dd088e0108aae8443008454c421d80422a3210dc02114e9084e0108a9284170084554420380422ab2100c02114b907ee0108aa683ef008453141f580422ad20f7c02114f1070e0108aa08383008455d41ad80422ac20d0c02114cd06660108acc831b0084539418b804229fa0c3c021152d05e60108ae282e3008456e412d80422b3a091c02115c9047e0108ad4823b008452d411b8042297a081c021157103d60108a6081e3008453840d580422a7a069c02115e503460108a7c819f008452c40bb80422bba04fc021156d025e0108a64812b0084568409380422b5a046c02115d1021e0108ad880c70084536402d95a60086a798020802303fc84d918d002246f2011c2c9010e27d2010d44326d2046c01693f50e4e1ca4111802129321fbc08f80f10006018c01180bb011a3bfc17e408d87320082011c11f01e2008407f817129325cbc02b811d073a008cb1483a10a6e0eec18082e7012a4a6c1244063ae5e001c0108063073a0de418d8dd8805b047404f808d02360354016408d813e023404983d1012d027e00384e9044600841bd809f012e023404985ad04265b54001882502361ecc05980cf08ce07040e18185028a0344018812d030e07847cc831b12ae0662068c02101fe015c8bd863d1b3d027e111802101fe047408d80d502f1025e08d80d50126023408d84fb08ce) (q (ReplayFast.packedGroup 6 0x21c1c4818c81130104173407f845e1784a7f4013a2ce456c80f914922ba049c0094041803e0b8c020807f003600c4a7282dd0082022403f93690cf2036c0558d13066e000c121911f1d4102262b9937701121a42055d3a501d20eac68e8be481130cdc9de407f808215cc171807f1b0655c203fc07f26d201042b9804b01f60c340668029066e1a44001866525261efc8b391650966407a03fc04108ce4da42b982dd05c603ec161807f02d6021400195d6810b007c1218de080ff00c402b801129ca059c123863d305e462c897833d0ce21564b7685c52d025acc41a81772bda0542020c0db003e0b8c020801b00d201fc22e846700ae0a845bc8179091e35549b48f7d1a7635c421182531ac901fe9b4804105c601a403f82a102f22de41218d3b189a000c0de407f89d20b8c16e804100d2004402580fb016611849b484fb0006007c02b801b058601fc80082a309a21bb41258243091e0a94af08d2b037a2daa03fc01f003618fc8b9902122de45fc892915b01364bac02289f7105620d48a592c9106e1e7425682a72b3656048bb818f091e4b9c725812c80d31414387404181f6010423381e109520fb2020c0fb009616a498f401d803a000c0ef801f003a000c02a843b01f611dc19a804105d644342b481bb055a00c4238843f0486289473d831f0a0e13ec3df915d2f0645b48b284b502e1010602a801d01f610ec0278003087200c49a68335051a02a423888f1252a434423b85071b92244c0ae401d803e015c21c8055087600c4020801d056e14240e98069212e0a8484e908d00fe12ec898801b02f2077415d401d8586010402b843900aa10ec018801d00ff004476e909d211a423c080803b26be017496b882b105e148c2e18757115610ac848851d091e11843879097097605e2020c0550022015c21c843b00ca010476e908d1f0a4d7c41a8785117e420417780571f0a4234008908f108642442ef80af03ba4aea02ac01f0062015200ec2c3003a615203ac057046e07ac31e8b4c80d3012402d8237056e032c0e681c700ea015c15b81c7039a00441a2803100d25a040f5407580b608dc1bb833906e2094400e8a5680d3007c9c5850905660d141b8816d00620a5c12896a480b703fc0348065003a1174233805a80d303fc19f8ef90022019478f8067007209043e587c7106622ac3d4845d08ce469c15092ce80cb01a40328069002201d403f98551e3e10ec8e1817300ad01fe19f801f046e00c4525829d00be004402b8567048d01d600f8011046e3ecc018833f12823ebc14e820f00bd01a611b88e880cb019402b80110aae2bdc12087c50eb61f1c455801d087608dc22c80690c7a24d4ac8980503c901a600e806508b2015c008855715ee09043e5878308763c6c8dd8faf2af606e48bd406580ae007421d82370022018431e95f880c3007c177824880b711cc028c01d087608dc008805700b2014478c980523761c1c8d04051803e00443728057003a10ec11b85570cf2016c123801b049201445df405b80720904ac487c523461d6c142863d01b9016611b82d300ce53940f5401d80220074787803900b24624372805b23065624169916e80b7004400e805923121b947878039046e155c33c8023224e11dc8b7870f26220b4c3e488950e3a461c02d8021056e33ec8ae938b00c9016e09b819480b3004400e8f0f00b23e8c97687cb0f06016c8c18057117e449c00f8fa31e1e015c0b9918b046e159c030843901e60cc44784059807200442ab81d308c20adc8c182c30b8609043e388ab085245ba00ec01d00b2074c09a82b680b713dc02b4059846e23a4ac2401d846e007402c88e91c1d016600e823709762924ac2401d8022155c00e84bb00b208dc02382410f9620cc4688f1880b3016c008401d803e08dc02380110036007402c8e0f00b70b4c8bc405980b226c43728e0f10621954161888127620adc26581a709f1007611b8047002200744d88e0f0cb60b4c8bb401d802246cc78c8e0f00ce17b4502916680233c7400880690682016c034801d0a86049202dc01100d2016c05591c500d201d400e91c1231a59ec416875b010a45ac14395492332004407d8fb1006a5284292871921e620c444a92f3009e551434297f5096a1b7c8de91b7026e4eccafa89a300ae01fcadb952f1b5645f4044825913cd02ae034834100210216034833b002101d6034812500d200748e0828700220d048e28551002201a407d8fb1006a00748e0807f086a09848cc4069803a5ffc0349199086a01d2034c069213600748e0807f081901a600e97ff21360044024807508ce11748de91a5010a0cfc03480672ef247148db830322f9021600e97ff00ea11748d28057213647048b5829d010a0b0c98481d90f8643cc3ab90051b224ecc8cc4085803a5ffc03a845d234a015c008909b0072470415b80cb10f60a543e18d9b233101d6060909a80cf01a402480fb058608b4898405b866a455a00ec0570876463401d859b002200c421c91c52332157402e8075083209cc415883502421e1400e80fb00060cd46d38fb100fe45ac8ab82c3146219745229642803b10ec8c6803b006247142ae8419106a1f342cd807521360a048b5801d1f62248c8be401da13600443bc80208023016c05591c10006426c0428031238a463481896cd11d23c74042805b0156) (ReplayFast.packedGroup 6 0x18f401b817723164d7c2ac8835022a003495491c320f6054409f91b4808700e402b829b00be010c9b78047271a44dc07d80112d02091c0b3863d02ee462c87880c72a49011e01c829b00864dbc02f805700c2004431e918b0ab2011a030c0390536010c9b7856f2f9207240ef8061087a108c08382750441018601c81df0536017c02b937d091e10f40838b47223e01b42878143052608e498f830d05f20f8a021c0390536017c02b804100c2010c31e868b0021010e161805f23161a2c02140618072015c01f80771f5e008cb408247068243c4562902f00fa45ea023cf1b1f5e1cd487840438022156402b863d048e3ebc56289e513cd00e600180278072010c02b80ff0022009c8468edd213218f41039071008e4d7c416805b90aa18049d94043804e03fc008805b06be010c03082d305bd018607f801100ae18f486082410f961f14419875b26be618496185232b21010e013805b06be03fc008918b26be20d43e689ef22f500e621e802781fe004402b8435004e0cfc03080430166043401a80390c7a059c84c95010ab6090427b87cb23461e0c22c88f90bed00e608680ff002200e4059833f01fe004484793bb212211641444043886a015c013806100863e1484c908f08ba01dc848847b0339010e02b8027067e03fc00880fd0c7a059c7d7846708ba17dc8d1804322f503f621a802700c203fc07e8faf1f4a23a451540fd81fe00442ad843500ae009c030833f08ba03f4813902f204a0b6c23d8585113e565a07ec0270ae210d422e8467003603fc00880292ae203f4259919f008645da07ed805237646548bc82d303c5018619f80ff0022015c1238edd1d8a00e4755846708ba3c6478980431e1900e607f80b305aa0182013c057086a03fc0088021004e3c6c7558edd2ed23c4478f80650a3e00e2013c0ff121e008402b84350022009c02d8f852132423c086803500ee4eecb55909108b2601421393a2804f243c0108057004e3e147d78fa5128201dc6c040278022015c08680271ff6426484e908f00ee4eec00d9091097e06a2013c057002205cc013403981fa11647894027804e06c427b803881fb3b1478c8edd05fa3aaa00fc01f01f9067e00f8f448037007c00d405f803e017a061c01f0185065600f824882af007c0ab4193803e07fa0c7c01f037505f600f869282e3007c49f40d3803e034a0b6c01f1bc105ae00f8a2482c7007c6ef415d803e4ee20adc01f044d056600f8cc88273007c59f4137803e337a091c01f0245047e00f811e826b007c6a3412f803e33a205dc01f0175027e00f809e824b007c65d40f3803e2ed2075c01f137103a600f89b481af007c5b240cd803e34fa064c01f170d02ae00f8d48811f007c6bc408b803e33aa029c01f19c901360018022804f008c0018026807311648d14027a13200847d791c3004603fc0088065205e009c17e80aa804f1f948d14021803e119c01180ff05422d1422e8057000601340138435004200e411682992262022c6498249091e080a01cc01f03a204e410f8d0906ba0fb40294027803e008c07f800305ce036c161846705422d1422e8057009a10d420f80270b5200e4029c01b00a30aec0bc403981fe00441f6805b2132427484b80392129009e04582b929e218b401340398c7a2192011c053011e45a4011803f0021008e8e18f1b0d8e1f2c3cd80390abe178c0648faf009a117423391a3036246ec01180512b1244bc81782c3045a12fc0bb82d88193470c02b85e31e361b1c3e587830f3602cc56284f700ca03248d180ab88b246ea047c01f00a608dc525829d00be015c03bc03f00bb18f400840538156015c01f8011154618f406680531e3e45b414384352336017412a92c72066228c07d87731f664ae4c404053819a015c055803f002218f4551843500a603ec03b915f1e223e9435682870a36227c455812f22e101de07d8057007e004431e857f00ee3c2c75586ad0b4a227c455812f1e1901de07d8057007e004431e80771f3e4df49dd916108b2456c213916680ef017402b803f002218f43568287011e226c45188a1113e1d5c3b988951156364406b807708b2625c7d340d78dca17bc293868480ef3eb43f0988080a7007c0668057015600fc008863d003610d455180d701ba014c80f83e91d8a4094047889b114212a43ab8895203a364432e90270d0a11643094053803e00fc008863d003610d425f805322be465478886ad050e05dc233851b1f4a228c0868e6080a700fc008863d0afe014c7858f190d5a116423385a51e263aac44d847b2c41014e2ba8053007e004401b80e904e60a1c12691670586010422c8f9f00ee4582074c037007e004431e82552d564df4233916681bb459478b919320560a1c12a40d780ae00fc008849909720fb4762902508b2119c7e5902727763dda066c057015600fc008863d03d5032e52580d681833c7c3728f188157426421a9197015600fc78d8057018206c423384591f5e21f48d140c180ae3c6c8b48435232e017401f8011015603047d78ac510fa33e4c4091a3225e1dc43b784590f321dfc8dd80c9066a1c3c478824301a903268e1902f097e1f7a060cf1b2386119c07d91bb205e12fc0bb8971036e45ea055cf1b00a615d4139824d00823ebc01a82c322d2470c01f801122f6077c5628aa30dce06ac8d184593056)))) (q (q (ReplayFast.packedGroup 6 0x10e01b82c311d209fc8984037808600dc02580fb00064e22021c0370682016c026843d06f6016c021803701f601bc2cb804b252a0b0c1a0805b009a013c19a8471221a33ec0578997056208c41dd89a314361c0c39780de80db03ec23b405b803a00da025c03706820bea01bc0750096016c01b800322da407c036915d25d620c444a82c322b6078417d93b5002208b472f86e7034e45940a086752cba459c43f84cb095901d601b805b00060bec9c4405b802600dc161800300b64e249da8133226d01a680f9149024e45744f495712bad016e161801305c900de01b803d8586004c02d403780ea01a40258011058600f40189291045210ec054827300ae01dc01b902113f240cc11686e7002900de0bb8037038a1dac3ba87570f9e20d49af918121ce5f64b08834f08f2030a03bc2c31e1a3c7c16686e71e0a0054116403d80d2012c00882c3007a0b3403b827326de44dc551807900fa3c6c7878d111e3d01f61618177050e462c89791c3045a069c13240799d8a0a1c8174077800201a201ec069007a000203ac069058610e400f4069802201d403e807f00ee01a403c8177006e02047d78fa10a9e10d402b976d0c7a23442a2883507a60542040c01100d201e416b917b0a9e004403484352e425b0cbb6407f802201f403a807f01020b5c75540819e1a01fe008807900fe45ec2a7898904a901fe03c8011267a153c107825480fb408416b8f7680f35efc01e4075802210e421d95a32eda15640348077083220d43ba818f08725f1402b807502ee56b4518827b1f2101de7d282d722e101d60c7843905963f2cbe2808080db10ec02640699d560b5c78640618006016621d802680ab2de42f6801a802700a4023801311d21414023805506821c3a02ac003008e141400982c3252a11d402380550a0a142436894790a764e24ae787da8027141402380110a120b0c14c82b700b21a3c3468061000644dc19b826304d20424c43801328f25ef403c807f09560c3412f820480c3016428482c3056e0a6428282d100b21a3c28482c3056e14140238011003617ac240806102fa00c419982df12d6618418e980480c3011c1618509056e120428282f500c20b7c0db8b950a120b0cc0d9475022d01860188059808e01a2010c43b00410156094988680a300c400f404781620bea00cc055000d005600a9449043e1424283939108421cec395843500ae00fc053974700310056a248509034e141c9c8873b0e56015c01f94bf29ce00540288047003634ec51b8a3502f235c46b282530322108ca78809c80a314245bc804785660c34c1e9834807f034c0228047007e03240c6848f16e1011e028801a808b02ac8678086807f085c1c68def28420234047942d1ab5007e015801f08ce118421e800d29d608d2006c02b0019007e0158007002200e402b801f08ba10d49b781eb14965a04123863d2132465c8d1855b060211ec0b380591efa300a00fc02b003e10f2015c03904e6000414e401f80720034525823501f644dc03785972d8a4ab44e88676801b001c008803900ae000402f863d00ea4262003c0ff0d160114525829d000e016c231846b007e03fc0ef850905c21b5c14c82b7223e129c31940078d16003407f81df0d16015c0228a4b053a011c00380cb007e10f40cb80610d06314c284874b0c121414015817f059e60d4c1c801e80c342748c790f512063c7a023c187223e4df2003c0ff008a032c14e8a4b0d16015c01f843d00de4eccb62955f29d64ab4b6485d5000e0bb42318197005652fc184813b06d204340c3404580c2011c02240618d16141402dc2e505f5011e01c803f04e60c2c14e829b00021a2c21e93b30b2e11bc17b85d3131e0a4c1ac814704e21b2c3a5826a808b00fc021868b087a0bdcaaf4043846a010a01dc03922ba3c2c01d916900ae0044b40935f040e20b421e805b21c5000600082fb0082003605882e4800303ec01c8057002200040118467086a0cdc0069681048e059c31e85f72532539401b8177232e06dc4f98104801b012c00085750072008c22e80fb086a0264020833708ce4dbc02b8195001a14249c598a50266024406193b4801b006c0208195002203ec1318299276a27e4aee800d237612cc8da400d8a9e03742598f1904aa12cc8ca4001802203ec02080430072015c023805f032a10f4037859700c200048ae8f0f204600dc0bb8045231e1ab4bd988a3114a4ecc3cd8773100a020c1c9800d069e053c16281a705910116787915d01f6408c0bb804b00820cdc8b782cd224e098c05185092716277412282092f01000601c80110082011c0ca806101f6015c0008f0b1c2e407c76381af2cf63a54415882d0afa15ec090875b0a361cf4022916d0d660cdc469914911e60e02022c6e722b500062a780fb00da0114b3d803b105620d44168e950a8a04843ce875b0a4a15f42bd851b0e7a1ab40628177022a41ec0a88001001a46e4278842509522132022cec51e3e011435684c1044901b62a78041032a03ec19b806d1e1a3b1478480452dda049c74a8545105614941e4969480db15cc33c854f2cf600ec41588350a8a048436f957100da4084966902b07920362036c17720f605441e9917680c303ec78d918b22d240bc2ac88d102ee20d48bd82cd02a244bc0d38262808f004407d80410072015cb40824702ce) (q (ReplayFast.packedGroup 6 0x18c9be965f009e006a01dc057007600e40ef816d04ea01740b740438072008a01ec02b0d16007c21d843929e24ac40b8856905d100ae00f80090026015c0138031087610e400e94f1007a60d498f802b09f612941848470804f015c0ca8007007200fc0ef965f1f5e2b14145401f8012019c02680430042016c00f82a9004e10f40039369001249740f5803b29ca00b40cd404380ce01340218049003e036c0139072809b010400f404380420134021406780860084018801d0099010e9b480210012004c021803108720beca78806b01b6019a035c03d00ad019e02082e705526142021d3690012006c00394e5003e010417380db0085016e0188eff222501160358015808a03fc00880030026005401380310a0e007421d80c1306a09ba022c509005a004c022830f000d011600a81950a0e597c0189846805b00b400993ab008a141c3458015021e0d0415040458026036c9d5402d80263dec9d54025804a002403a402580b60114a5f847900de019c012809300ce01bc0228479297e016c0128b67005a019c037804508f252fc02d802500f6351402d806700de011423c94bf004a1b04275849b02f62f5c10f8507002632347b380db2bea075c1ae402d80ce01bc0228479297e016c6a080258e7e168c341802d004a27fc5b08d3d042a01ec1c786b50d8213ac0c188dd11aa05340a487a50f16206c44b818130ce07c40f481610222042c26a40258d06168c39f869512f61abc5b188d309d60092016c095005a00bc023405b825a34e45af806712f634ca022c067008a04b46958d3922222d7a022c06f00ce01f40228d2d1a8244445b0404580b634bc0228d4516ce123c36084eb00f63d8c0bd850717ad016e39f85a312f61a543418b5d0d5e123c02d407d802601bc39f8199012a07ec049804704ea185c34a868302ca073ca7c802d129e0342037c0670012352c004806e805f1a0c0174075823e02ac09a815700361a0c03a407780824cfa03ac067023e05b406b80ab019a01ec465406f96d2021c4bd8d4280cf019c0378075129e30da03acb11001230f4083805f18661a0c0178c3480df2e4c03a8c3700de002461e8107162230cc341814b2e9e30d203ac05f042652fc6188073891e015a037c009187a01bc5c984f1186501be0048c3d00ce036c61984eb292230da033c0131801018e47087bf0539016e07688da80ab00245c44047a6d201cc0ad809700aa011c03180cf00b603dca30405b80aa033c04b83d1008e018c07880a100b61a0c08c405b808e018c02a80cf09de01ca023c05b00de046c0ad80672e2a370c078811d01ea1fe4469804680cf00240c68055019e01bc04b9461103a1f9c08d806703ee57bc14f946d297e0682033c009031a0154067809728c2019c078406f80de01ce004818c80df015406784fb2a3a025c03796d506f609d411f88b529561462033c81f112e015403380ce80df207c44b80f100aa033cb3781f700cf03e4115405580ce004c2848201031a036c11580550a0e524403184eb22f1019e009938b0402036c0aa405b8026080202ac097078a07dc1e783290401014635283808097039430b874704320f6c412881d10461e2c4278899050611fcc2d80730afe17a42f294ad0b561af444d83810eae1a6421640478d2e0e142d190d6804b126c4348875004900a604482ea8013011c0048505005211dc028870e801350540fe85050052012c3a5831f0d1a1a3c3869479001236140da404b89fa1d2c025404f8176056c0919421023d012e367870b01621c32022c0451a2e024c09a94bf09f634bc24786170096352c0278055030a06242728bd7087e4fe442588b72c9e253c646405581262d9c10a80451a2e04d4a5f8d2f0c2e039424783dd00aa53040b28d4080ab013c0498b670096352ca5f8d2f008a345c2658a11141a04d421f978d17ae2f2c69c80e5091e185c10a86c30e7e13c40a587b52e021e9ca5d85e50bd219fc3d587b10136212c44c87b70c89013e5b3804b1a9652fc69780451a2e3504393809301ca0594049821507ba4e4469c8bd709e2052c0c4840f2789012e025860d0939012e2848bd70126084409a94bf1a5e03942478c8d016e044c3c3884b27f210fc36b4045812604d436d81a3297e13ec69784e5091e039421f93f910a21e3402285092a362f5c64682110621011609a94bf1a5e024c0d186db09f6139421f93f9109622dc30b848f1a96593c64683bd012604d414f82a919964d9c3f6884f27f252fc697403f802601740ca403780260652015c4d72b6a56dc29f963c8043015c0108041007d008621d801f08ce5474014843b0026117423480db004215c421a8f7d0d22199c3328011004e00ac01b92df0dd6062c8b340438552400201fc43b003d00de01b8044807b0654105848f192100de0c9803e802700f400980310096013a009c04f006e44c405182c30026010c12b82a10029004e03380770022004c01b848100b64c7c1af8055003617b40bc807d2116423484a93cd0839019e0278067004201ba033c04f006e019c05f406f80ee00440098037090201bc02a801b0bda05e40f084ad099613ec03e8075211901f600882d322de50f403d8f0c80ef004401b917f05a6427203ad08b212e06dc43f406f806e120400895ff05a64f9202dc021009f00dc474404daa620782025c2c3003d) (ReplayFast.packedGroup 6 0x45a401191670dd621e402b4023882600448b4854f0092597c242400fa03e008caf491690a9e008c8ae800f22b5006e01e801a803f007c00d4007800e040202fc2f101dd00ce019801a80bb0bc4ad5405b85e20af202cc0072131014e003908c809b001c7fd404b800e3b72023c00721110116003909c8087001c847403b800e4252015c007027a3fe2006c0072115002e1cd801c800f010c003800903e6001c07f8043046e292c00e4007803200ec0158237069200c4525800b001a010c01d823700560d240188a4b00be00440098a4d0f961dcc3c1835f000d002e021803b005608dc00883490062292c0098a4d0f961e0c3b9805f00423a9c003c01300ae001c1238faf021a002cc4b4043803200ec11b802b034a0d2201dc019005600e401881e0805700ec0158333009900ae015843b00460184015403b805610ec11b803a8057010c0158273007a0162015c043008e00f4015833301fe010c023828f066210e4178823706be004c4e1823b0f861f3c3e5883300960112015c02b008d014600c80bc808f00740218237053a0a5c07f833304b615dc023832129fe0efc15a95f328c9011e0218237053a0ccc19880ff1ae6004cab6931f008d010e0298051066203fc11b83331386004c05287cb10660d7c02c80ef0872015c02593f31e1e460402190e680b3014402980ff00220cc411b83331386004c05287c9102a0164aff931f00b655b41cf805d07d60f5400e86e714a101761ce805b86ca00da02cc013046e383cc30801c80a7014407f8333066209cca988013008d014600c8051046e01341a64051846e0a74015c031046e00aa026c237003a0944525856502b9012e9af8010808f50f411b8011231e076c5914045a302578c8734037846a0072017c3fd003500769b4802f0012035400e8025020e00dc10d9751030d00de00e8025020e0e3401b805e805f00740128107071a017c0178037802a1a2c28380db008a11da017c107003a00940178b9528422e5a017c107003a009402f8a29104a206c41088d7071a085c3a3803707a25d440178c3f297e311c622951f01ce079c12992a530b202d40a9402f9046226402f8747091e185c026942d005e13ec62340378012314a017c81f112e20741ed86c100a224aa00ed36900be002458f873f008e009410c804b308a00bc57a80371632007458a403780be002458f873f008e13eca5f942d162500be012804700be002458f873f0096611440f8897006e253c083802f1629012e012803700122c7c1e880e0806f004c584402f82622c62015c0190699006e015805b2e2a027401b8009199a018c0ac8cc500362ebc59a894f199600bc663401b806e05640d68b350036331ca5f80731981006e01b8009199a13c400d8037166a02740a2803700c6052c7bd8bae806f00dc0258b40806f027402e86830096011c01b80532f122cea029c3eb00960164023805d0d0600ac02d837b0a42253c59e84eb015a0f1403240378096011c10c80370e8e2be4a30801d00a501760048b430097012c0048ced013a5084671404b806e017410b802b013a019ca309751003a208c4dd89bd19ce2264a5f8cd1091e012a033c09d00d601b4a108cdd1766253c033406d8026319c5db894f19cd01ae01b805d07d601b45db806b0a4232c448b882110da05a4670406b8026319c015805b07323384037806580ca01aa037c27919ed01b6275838d0d065084133806b1766004c194806e80bb085c00981c302060e3404e97510d0607bc4a781f50d8213ac27383c50652088a029cb3d297e13eca168b368097012c0264037806e0024045403780ba03cc09c809f043200dc04e812f071a1a0c194806b0d860f1427384eb129e014a02ec12f00ba04e2033c06d0026018c033805900df0274a108c6480d701ac65e8125001201bc5d68b33197e253c04e8cb9005e32da037cb33001232fc0368cb300ba32f2036c02b2e2a016a035c01318bd019e0098c6680cb0c64bbf820d04ba0aca031c01318c101660098b20805709cc9b4802b004a016c097838b026e027c004808b01d603a405c813880570094009805b0056070c6328c670b461a54095402b8056000c02c803902d600c400c809d263e4facc1a402b804a016c877802b0d16015c00996810876018c020950e80c70024bc18047020607bc0e0805daea20272015c68b004a016c06d802b21de0116022843b2cbd016e10e805b00ba2e340318057005a036c022937c80bb01740128063820e002460c805f12ce30546098b0b005e027202ec05700123064a3088251036087402f848f181e52fc6098c1527de027202dc01317f5013e2b48076809b185c95b4043847a017a00ed461104a206c3d983d109e21b0408c81bf09722fb200dc09d198a5bfcba78cca8033010c00c801d003500660218019003a0a74525805f000e015a021c01d0071006600e8043003200e4026806d0682008a026c019003a00e4525909900ca008400640438086007401c801b803645a40ef801301f63ebc0138ac5048609d2021c01b003a00e400c8a4b0085006e02b801900ba006c01f801d0072077c0f580fb010a5e0c0274049a2ba11648b04043a1320194233800c800f166c003805c807700e414e402b8a0e11da00fc03d00561a2c00f80090076107c210936900ae00e402186912c9a199417582ab2526))) (q (ReplayFast.packedGroup 4 0xd7c022935f098220c4417827d001900060008009000a006480f80310876004c0ca8273008e45b48ae95e9051a10e4785855d21c6457cbe282af25d6160c415875700e610aa004c005002637240008031003210ec139843900125ac4146891302e9000614e8273000a004c0008026801301340298047008a010c98e804a800f01e480f4005800e00140ef4007801200c400c8007048600740128009000a063c020868b0586078400587bf005a057cb65838907160c645ac400b8876407c008915d1f3e456caf48070800f00240288005801210ec001801906be00140058031000e00ac34589c327e6106c41788ab106222541618011008a0c14006400780620784001839b00be067c0179486800b006400780090d1600a42dc85b5052200c421d839903c24f0c0268053008a001c002803a801f002434580310006058c014810f073a5bc402e801a8013003c0ef8008801f00241cb800b00060bcc01086dc80130024011837b001e093c0198243053900ce00e8025005a057c0b6827507120e2c02a861901c60b1ca30402380120dec007868b00461efc01980288047292c14e801c801f0a6c01b4009803200e4023824b0d1601047cf80110586407c007833722b606cc011800900d1008e80f804700823e7c161868b00223c2c8ad81b3006a) (q (ReplayFast.packedGroup 2 0x1c027800b0062005c0b1801f001e002486840078002004c0078046800b00e400080190026004400e8007000a003c8b485a3001900160028014803700141374011800a0652007c0052755003600287fc801700149a64009800a016a000c005000203fc0088003002600640268057007e016421d803100a6) (ReplayFast.packedGroup 1 0x4da40008005000e000c01880450876014c0098019009a012c260801a800f001421d80010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36767 : (runProg 6 (evenMask 217) (s36767,get4 s36767 0) p36767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h68 h88 h90 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z7047,(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R Z4530 u107 107),Z7656,(R u79 Z747 79)⟩,⟨Z1659,Z5197,Z1659,Z1659⟩,⟨(R u102 Z2789 102),(R Z6267 u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z164 u36 36),Z3746,(R (R Z7188 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z984,(R Z4762 u107 107),(R Z7827 u104 104),Z984⟩,⟨Z2015,Z5362,Z2015,Z2015⟩,⟨Z2976,(R Z6575 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z349,Z3978,(R Z7343 u94 94),Z349⟩,⟨Z1171,(R Z4913 u76 76),Z1171,Z1171⟩,⟨(R u102 Z2382 102),(R (R Z5632 u106 106) u107 107),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3215,(R Z6771 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R Z590 u44 44),(R Z4246 u124 124),(R (R Z7522 u24 24) u88 88),(R Z590 u44 44)⟩,⟨Z1401,(R (R Z5049 u76 76) u124 124),Z1401,Z1401⟩,⟨(R u49 Z2598 49),(R Z5959 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3376,Z6900,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R (R (R Z7084 u24 24) u88 88) u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4632,(R (R Z7698 u94 94) u104 104),(R u79 Z792 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5244,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u127 Z2834 127),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3797,(R Z7220 u104 104),(R u65 Z225 65)⟩,⟨Z1025,Z4784,Z1025,Z1025⟩,⟨Z2104,(R Z5407 u107 107),Z2104,Z2104⟩,⟨(R u127 Z3062 127),Z6691,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4052 u76 76),Z7393,(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1268 90),(R Z4937 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2512 49),(R (R Z5691 u106 106) u124 124),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3242 63),(R (R Z6807 u68 68) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4311,(R (R Z7542 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1452,Z5077,Z1452,Z1452⟩,⟨Z2658,(R (R Z6003 u68 68) u104 104),Z2658,Z2658⟩,⟨Z3434,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7117,(R u1 Z42 1)⟩,⟨(R Z889 u26 26),(R Z4690 u107 107),(R Z7730 u94 94),(R Z889 u26 26)⟩,⟨(R Z1892 u38 38),(R Z5286 u107 107),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2881 u24 24),(R (R Z6394 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z271 u38 38),Z3831,Z7254,(R Z271 u38 38)⟩,⟨Z1075,(R Z4832 u107 107),Z1075,Z1075⟩,⟨Z2156,Z5456,Z2156,Z2156⟩,⟨(R u63 Z3127 63),(R Z6731 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4120 u76 76),(R Z7446 u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1334 90),(R (R Z4964 u76 76) u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2535 113),(R (R Z5741 u107 107) u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),(R (R Z6836 u68 68) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z695,Z4368,(R (R Z7564 u24 24) u88 88),Z695⟩,⟨Z1502,Z5127,Z1502,Z1502⟩,⟨(R u49 Z2701 49),Z6070,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3467,Z6968,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,(R Z7152 u104 104),(R u1 Z101 1)⟩,⟨Z953,(R Z4738 u76 76),Z7756,Z953⟩,⟨(R u102 Z1959 102),Z5316,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2930 49),Z6535,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3866,(R (R Z7307 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1112,(R (R Z4887 u106 106) u124 124),Z1112,Z1112⟩,⟨(R Z2343 u111 111),(R (R Z5497 u107 107) u124 124),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3182,(R (R Z6753 u68 68) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z517 15),(R Z4166 u107 107),(R (R Z7504 u24 24) u88 88),(R u15 Z517 15)⟩,⟨Z1364,(R (R Z5006 u76 76) u107 107),Z1364,Z1364⟩,⟨(R u49 Z2551 49),(R (R Z5840 u106 106) u107 107),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,(R (R Z6863 u68 68) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),Z4484,(R Z7614 u104 104),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5170 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2750,Z6155,Z2750,Z2750⟩,⟨Z3527,Z6995,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3591,Z7058,(R u1 Z7 1)⟩,⟨(R u79 Z754 79),Z4542,(R Z7670 u104 104),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5203,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2796 102),Z6310,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z194,Z3765,(R (R Z7203 u24 24) u88 88),Z194⟩,⟨(R Z996 u24 24),Z4767,Z7839,(R Z996 u24 24)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5368,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2990 u26 26),Z6615,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z360,Z3998,(R Z7350 u94 94),Z360⟩,⟨(R Z1180 u88 88),(R Z4921 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 Z2390 112),(R Z5638 u107 107),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3225 u94 94),(R (R (R Z6793 u24 24) u68 68) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4266,(R (R Z7527 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1411,(R (R Z5056 u76 76) u124 124),Z1411,Z1411⟩,⟨(R u113 Z2622 113),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R Z6906 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4652 u106 106) u107 107),(R Z7709 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5251 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2846 127),(R (R Z6367 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,Z7232,(R u65 Z233 65)⟩,⟨Z1051,(R Z4792 u106 106),Z1051,Z1051⟩,⟨(R (R Z2133 u106 106) u107 107),Z5416,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3082,(R Z6714 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z415 1),(R Z4072 u76 76),(R (R Z7403 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1277,(R (R Z4945 u76 76) u106 106),Z1277,Z1277⟩,⟨(R u49 Z2519 49),(R Z5707 u124 124),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3249 127),(R (R Z6818 u68 68) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z676,Z4328,(R (R (R Z7546 u24 24) u88 88) u104 104),Z676⟩,⟨Z1465,Z5085,Z1465,Z1465⟩,⟨(R Z2670 u36 36),(R Z6022 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3445,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R Z7130 u104 104),(R u65 Z66 65)⟩,⟨(R u90 Z907 90),(R Z4704 u124 124),(R Z7741 u104 104),(R u90 Z907 90)⟩,⟨Z1897,(R Z5295 u106 106),Z1897,Z1897⟩,⟨Z2896,Z6443,Z2896,Z2896⟩⟩,⟨⟨(R u102 Z277 102),Z3845,(R Z7272 u104 104),(R u102 Z277 102)⟩,⟨Z1083,(R Z4842 u106 106),Z1083,Z1083⟩,⟨(R Z2214 u44 44),Z5461,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6738 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z463,Z4130,(R (R Z7489 u24 24) u88 88),Z463⟩,⟨(R u90 Z1338 90),(R Z4983 u76 76),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u113 Z2539 113),Z5751,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3292 127),(R (R Z6841 u68 68) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z704,Z4438,(R Z7578 u94 94),Z704⟩,⟨Z1509,Z5135,Z1509,Z1509⟩,⟨(R u49 Z2717 49),Z6087,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3493,Z6978,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7159,(R u65 Z127 65)⟩,⟨Z964,(R (R Z4744 u76 76) u106 106),Z7764,Z964⟩,⟨(R u102 Z1969 102),Z5326,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2946 113),(R Z6543 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3875,(R (R Z7311 u24 24) u88 88),(R u15 Z317 15)⟩,⟨(R Z1125 u88 88),(R Z4893 u107 107),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2348,(R Z5506 u124 124),Z2348,Z2348⟩,⟨Z3196,(R (R Z6757 u68 68) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),Z4178,(R (R Z7509 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1376,(R Z5011 u76 76),Z1376,Z1376⟩,⟨(R u113 Z2571 113),(R (R Z5845 u106 106) u124 124),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3328,(R Z6871 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),(R Z4492 u107 107),Z7630,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5176 u106 106) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2764,(R (R Z6179 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3538,Z7000,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3598,Z7072,(R u1 Z14 1)⟩,⟨(R u15 Z760 15),(R Z4547 u124 124),Z7685,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5215 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,Z6335,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R (R Z7207 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1011,Z4772,Z7852,Z1011⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z5390 u106 106),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6643 u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4022 u106 106),(R Z7355 u104 104),(R Z374 u24 24)⟩,⟨(R Z1256 u26 26),(R Z4926 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5655,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3229 u94 94),(R (R (R Z6797 u24 24) u68 68) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z643,(R Z4288 u106 106),(R (R (R Z7532 u24 24) u88 88) u104 104),Z643⟩,⟨(R Z1415 u26 26),Z5061,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2633 113),(R (R Z5986 u68 68) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3408,(R (R Z6918 u24 24) u88 88),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R (R Z7093 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4664 u106 106),(R (R Z7715 u94 94) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1798 100),Z5260,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2852 127),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z244,Z3817,(R (R Z7241 u94 94) u104 104),Z244⟩,⟨Z1058,Z4802,Z1058,Z1058⟩,⟨Z2142,(R Z5441 u124 124),Z2142,Z2142⟩,⟨Z3093,(R (R Z6720 u68 68) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),(R Z4080 u76 76),(R (R Z7409 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1317 90),(R Z4953 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2527 113),Z5731,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R Z6823 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z684,(R Z4344 u106 106),(R (R (R Z7551 u24 24) u88 88) u104 104),Z684⟩,⟨Z1490,(R Z5095 u106 106),Z1490,Z1490⟩,⟨(R u100 Z2679 100),Z6035,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3455,(R (R Z6957 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,Z7135,(R u65 Z70 65)⟩,⟨Z922,(R Z4724 u124 124),Z7746,Z922⟩,⟨(R u102 Z1905 102),(R (R Z5301 u107 107) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6494 u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z287,Z3854,Z7289,Z287⟩,⟨Z1093,(R Z4853 u107 107),Z1093,Z1093⟩,⟨Z2314,(R Z5486 u124 124),Z2314,Z2314⟩,⟨(R u127 Z3154 127),(R Z6742 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4142,(R (R Z7495 u24 24) u88 88),(R Z482 u26 26)⟩,⟨Z1343,(R (R Z4989 u76 76) u124 124),Z1343,Z1343⟩,⟨(R u49 Z2543 49),(R Z5820 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),(R Z6846 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z712,Z4452,Z7591,Z712⟩,⟨Z1516,(R Z5141 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2731 113),Z6107,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R Z6983 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3722,(R (R Z7174 u24 24) u88 88),(R Z139 u68 68)⟩,⟨Z969,(R (R Z4749 u76 76) u124 124),Z7768,Z969⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5346 u107 107),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2955 113),Z6557,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R (R Z7317 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1129,Z4902,Z1129,Z1129⟩,⟨Z2367,Z5597,Z2367,Z2367⟩,⟨Z3200,(R Z6763 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z567,Z4188,(R (R (R Z7513 u24 24) u88 88) u94 94),Z567⟩,⟨Z1388,(R Z5035 u76 76),Z1388,Z1388⟩,⟨(R u113 Z2575 113),(R (R Z5852 u106 106) u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3355,(R Z6881 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z735 15),(R Z4506 u124 124),(R Z7640 u94 94),(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),(R Z5182 u107 107),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2775,Z6202,Z2775,Z2775⟩,⟨Z3557,(R Z7020 u104 104),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3604,Z7078,(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4622 u106 106),(R Z7694 u94 94),(R u15 Z766 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5221,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z6354 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3792,(R (R Z7212 u24 24) u88 88),(R u1 Z212 1)⟩,⟨(R Z1020 u68 68),(R Z4778 u107 107),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2083,(R Z5400 u106 106),Z2083,Z2083⟩,⟨(R u63 Z3030 63),Z6659,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4044 u124 124),Z7361,(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1262 90),(R Z4932 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z5662,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3235 63),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4306 u124 124),(R (R Z7537 u24 24) u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1422 90),Z5068,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2645,(R Z5995 u68 68),Z2645,Z2645⟩,⟨Z3417,Z6934,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R Z7100 u104 104),(R u1 Z38 1)⟩,⟨(R Z885 u26 26),(R Z4672 u106 106),(R Z7720 u94 94),(R Z885 u26 26)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5265,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2865,(R (R Z6386 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨Z264,Z3827,(R Z7246 u94 94),Z264⟩,⟨Z1070,(R Z4811 u124 124),Z1070,Z1070⟩,⟨Z2146,Z5449,Z2146,Z2146⟩,⟨(R Z3097 u44 44),(R (R Z6724 u68 68) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4104 u76 76),(R Z7434 u94 94),(R u65 Z446 65)⟩,⟨(R u90 Z1324 90),(R (R Z4959 u76 76) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2531 113),(R (R Z5736 u106 106) u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z6829 u68 68) u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z691,Z4359,(R (R Z7556 u24 24) u88 88),Z691⟩,⟨(R Z1495 u94 94),Z5115,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2689 100),Z6062,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3462,Z6962,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3692,(R Z7145 u104 104),(R u1 Z90 1)⟩,⟨Z949,(R Z4733 u76 76),(R Z7751 u104 104),Z949⟩,⟨(R u102 Z1955 102),(R Z5310 u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2917 49),(R Z6525 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3861,(R (R Z7293 u24 24) u88 88),(R u102 Z292 102)⟩,⟨(R Z1100 u24 24),Z4858,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2327,(R (R Z5492 u106 106) u124 124),Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R Z6747 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4161 u106 106),(R (R Z7500 u24 24) u88 88),(R u90 Z491 90)⟩,⟨Z1355,(R (R Z5000 u76 76) u124 124),Z1355,Z1355⟩,⟨(R u49 Z2547 49),(R (R Z5826 u107 107) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,(R Z6853 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u94 94),Z4466,Z7603,(R Z720 u94 94)⟩,⟨(R Z1526 u26 26),Z5147,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2739 113),Z6123,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,(R Z6989 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z152,Z3737,Z7180,Z152⟩,⟨Z974,Z4753,Z7807,Z974⟩,⟨Z1977,Z5355,Z1977,Z1977⟩,⟨Z2965,Z6566,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z3885,Z7330,(R u79 Z341 79)⟩,⟨(R Z1153 u24 24),(R Z4906 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2373 u38 38),Z5605,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3208,(R Z6767 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z586,Z4210,(R (R (R Z7518 u24 24) u88 88) u94 94),Z586⟩,⟨Z1393,(R (R Z5041 u76 76) u106 106),Z1393,Z1393⟩,⟨Z2594,(R Z5861 u107 107),Z2594,Z2594⟩,⟨Z3365,(R Z6890 u94 94),Z3365,Z3365⟩⟩,⟨⟨(R u79 Z742 79),Z4524,Z7648,(R u79 Z742 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5192 u124 124),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2779 u38 38),Z6218,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3572,Z7037,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,Z7049,(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R Z4532 u107 107),Z7663,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5200,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2791 102),(R (R Z6294 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z165 u36 36),Z3747,(R Z7191 u94 94),(R Z165 u36 36)⟩,⟨Z985,Z4763,(R Z7829 u104 104),Z985⟩,⟨Z2016,Z5365,Z2016,Z2016⟩,⟨Z2977,Z6587,Z2977,Z2977⟩⟩,⟨⟨Z353,Z3980,(R Z7344 u94 94),Z353⟩,⟨(R Z1176 u88 88),(R (R Z4914 u76 76) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2383 102),(R Z5635 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3217,(R Z6776 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R Z591 u44 44),Z4250,(R (R Z7523 u24 24) u88 88),(R Z591 u44 44)⟩,⟨Z1402,(R Z5050 u76 76),Z1402,Z1402⟩,⟨(R u49 Z2610 49),(R Z5962 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,Z6902,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3617,(R (R Z7085 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4644 u124 124),(R Z7702 u94 94),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1765,(R Z5245 u124 124),Z1765,Z1765⟩,⟨(R u127 Z2837 127),(R (R Z6362 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R Z7227 u94 94),(R u65 Z226 65)⟩,⟨Z1026,Z4786,Z1026,Z1026⟩,⟨Z2108,Z5409,Z2108,Z2108⟩,⟨(R (R Z3068 u107 107) u124 124),Z6695,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z406,(R Z4058 u76 76),(R (R Z7399 u24 24) u88 88),Z406⟩,⟨(R u90 Z1271 90),(R Z4939 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2514 49),(R Z5692 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),(R Z6810 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4312,(R (R Z7543 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1453,Z5080,Z1453,Z1453⟩,⟨Z2665,(R Z6007 u68 68),Z2665,Z2665⟩,⟨Z3436,(R (R Z6949 u24 24) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7118 u94 94),(R u1 Z43 1)⟩,⟨(R u90 Z901 90),(R Z4692 u107 107),(R Z7732 u94 94),(R u90 Z901 90)⟩,⟨(R Z1893 u38 38),(R Z5290 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2883 u24 24),(R (R Z6395 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),Z3832,Z7255,(R Z272 u38 38)⟩,⟨Z1076,(R Z4836 u124 124),Z1076,Z1076⟩,⟨(R Z2157 u44 44),(R Z5457 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6733 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4122,Z7449,Z455⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z4965 u76 76),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u113 Z2536 113),(R Z5742 u107 107),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),(R (R Z6837 u68 68) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z696,Z4422,(R (R Z7565 u24 24) u88 88),Z696⟩,⟨Z1503,Z5130,Z1503,Z1503⟩,⟨(R u49 Z2706 49),Z6071,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z6969,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,(R Z7154 u104 104),(R u1 Z103 1)⟩,⟨Z960,(R Z4739 u76 76),Z7757,Z960⟩,⟨(R u102 Z1960 102),(R Z5320 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2932 49),Z6539,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R (R Z7308 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1121,(R Z4888 u106 106),Z1121,Z1121⟩,⟨(R Z2344 u111 111),(R Z5498 u107 107),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3186,(R Z6754 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z518 15),(R Z4168 u107 107),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u15 Z518 15)⟩,⟨Z1366,(R Z5007 u76 76),Z1366,Z1366⟩,⟨(R u113 Z2568 113),(R (R (R Z5841 u106 106) u107 107) u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,(R (R Z6865 u68 68) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),(R Z4486 u106 106),Z7621,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5171,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2753,Z6163,Z2753,Z2753⟩,⟨Z3528,Z6997,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3593,Z7062,(R u1 Z8 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z4544,(R Z7672 u104 104),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5206 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2798 102),Z6314,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R (R (R Z7204 u24 24) u88 88) u94 94),(R u1 Z195 1)⟩,⟨Z998,Z4768,Z7841,Z998⟩,⟨(R (R Z2028 u104 104) u111 111),Z5370,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2991 u26 26),Z6622,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z364,Z4002,(R Z7351 u94 94),Z364⟩,⟨Z1181,(R Z4922 u76 76),Z1181,Z1181⟩,⟨(R u102 Z2394 102),(R Z5642 u107 107),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3226 u94 94),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4270,(R (R Z7528 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1412,Z5057,Z1412,Z1412⟩,⟨(R u113 Z2623 113),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,Z6907,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R (R Z7089 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4656 u106 106),(R Z7710 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),Z5255,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2847 127),(R (R Z6370 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,Z7234,(R u65 Z237 65)⟩,⟨Z1052,(R Z4797 u124 124),Z1052,Z1052⟩,⟨(R Z2134 u106 106),(R Z5417 u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3084,(R (R (R Z6717 u24 24) u68 68) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u1 Z424 1),(R Z4074 u76 76),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u1 Z424 1)⟩,⟨Z1280,(R Z4949 u76 76),Z1280,Z1280⟩,⟨(R u49 Z2524 49),(R Z5725 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),(R Z6820 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z677,(R Z4341 u106 106),(R (R (R Z7548 u24 24) u88 88) u104 104),Z677⟩,⟨Z1467,(R Z5086 u124 124),Z1467,Z1467⟩,⟨(R Z2671 u36 36),(R Z6023 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3451,(R (R Z6953 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,Z7131,(R u65 Z67 65)⟩,⟨(R u90 Z908 90),Z4706,Z7742,(R u90 Z908 90)⟩,⟨(R u102 Z1899 102),(R (R Z5296 u106 106) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2907 u88 88),Z6454,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z282 102),Z3847,(R Z7274 u104 104),(R u102 Z282 102)⟩,⟨Z1084,Z4848,Z1084,Z1084⟩,⟨Z2295,(R Z5462 u124 124),Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z6739 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z472,Z4132,(R (R (R Z7490 u24 24) u88 88) u94 94),Z472⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R Z4984 u76 76) u106 106),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u113 Z2540 113),(R Z5752 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6842 u68 68),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z706,(R Z4446 u107 107),(R (R Z7581 u94 94) u104 104),Z706⟩,⟨Z1510,(R Z5136 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2718 49),Z6094,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3495,Z6979,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,Z7162,(R u65 Z128 65)⟩,⟨Z965,(R (R Z4745 u76 76) u107 107),Z7765,Z965⟩,⟨(R u102 Z1970 102),Z5340,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2947 113),Z6546,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3876,(R (R Z7312 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4896 u124 124),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2354,Z5507,Z2354,Z2354⟩,⟨Z3197,(R Z6758 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),(R Z4182 u124 124),(R (R Z7510 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1381,(R (R Z5029 u76 76) u106 106),Z1381,Z1381⟩,⟨(R u113 Z2572 113),(R Z5846 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,(R Z6873 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z732 15),Z4494,(R Z7633 u94 94),(R u15 Z732 15)⟩,⟨Z1606,(R Z5177 u106 106),Z1606,Z1606⟩,⟨Z2766,Z6186,Z2766,Z2766⟩,⟨Z3540,Z7012,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3601,Z7074,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z4548 u124 124),(R (R Z7690 u94 94) u104 104),(R u15 Z761 15)⟩,⟨Z1712,(R Z5216 u107 107),Z1712,Z1712⟩,⟨(R u63 Z2808 63),Z6342,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R (R (R Z7208 u24 24) u88 88) u104 104),(R u1 Z206 1)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4773,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z5396,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z3018,(R Z6646 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z377 u24 24),(R Z4024 u106 106),Z7356,(R Z377 u24 24)⟩,⟨(R Z1257 u26 26),(R Z4929 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z5656 u106 106),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u63 Z3232 63),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4290 u107 107),(R (R Z7533 u24 24) u88 88),(R u79 Z645 79)⟩,⟨(R Z1418 u26 26),Z5062,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2634 113),(R Z5990 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,Z6920,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R (R Z7094 u24 24) u88 88),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4668 u106 106) u124 124),(R (R Z7716 u94 94) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1817 u107 107),(R Z5261 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2855,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z247,Z3820,(R Z7242 u94 94),Z247⟩,⟨Z1063,(R Z4806 u106 106),Z1063,Z1063⟩,⟨Z2143,Z5443,Z2143,Z2143⟩,⟨(R Z3094 u44 44),(R Z6721 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4096 u76 76) u106 106),(R (R Z7410 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1318 90),(R Z4954 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2528 113),(R (R Z5732 u106 106) u107 107),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R Z6825 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z688,Z4350,(R (R Z7553 u24 24) u88 88),Z688⟩,⟨Z1491,(R Z5096 u107 107),Z1491,Z1491⟩,⟨Z2680,Z6042,Z2680,Z2680⟩,⟨Z3456,(R (R Z6958 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,Z7136,(R u65 Z71 65)⟩,⟨Z940,Z4728,Z7747,Z940⟩,⟨(R u102 Z1906 102),(R Z5302 u107 107),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6499 u94 94),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z288 102),Z3858,Z7290,(R u102 Z288 102)⟩,⟨Z1094,Z4854,Z1094,Z1094⟩,⟨Z2318,(R (R Z5488 u106 106) u107 107),Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R Z6744 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4146,(R (R Z7497 u24 24) u88 88),(R Z483 u26 26)⟩,⟨Z1344,(R Z4990 u76 76),Z1344,Z1344⟩,⟨(R u49 Z2544 49),(R (R Z5821 u106 106) u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6847 u68 68),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z715,Z4458,Z7593,Z715⟩,⟨Z1520,(R Z5142 u107 107),Z1520,Z1520⟩,⟨(R u113 Z2732 113),Z6110,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3506,(R Z6984 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z146,Z3724,Z7176,Z146⟩,⟨Z970,(R Z4750 u76 76),Z7794,Z970⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5350 u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2956 113),Z6559,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R (R Z7318 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1141,(R Z4903 u124 124),Z1141,Z1141⟩,⟨(R (R Z2369 u38 38) u48 48),Z5600,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3201,(R Z6764 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z573,Z4190,(R (R (R Z7514 u24 24) u88 88) u94 94),Z573⟩,⟨Z1389,(R (R (R Z5036 u76 76) u106 106) u107 107),Z1389,Z1389⟩,⟨(R u113 Z2576 113),(R Z5854 u107 107),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3357,(R Z6883 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z737 15),Z4510,(R Z7641 u94 94),(R u15 Z737 15)⟩,⟨Z1629,Z5184,Z1629,Z1629⟩,⟨(R Z2776 u38 38),Z6203,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3559,Z7026,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7079,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R Z4624 u106 106),(R Z7695 u94 94),(R u79 Z786 79)⟩,⟨(R Z1736 u36 36),Z5235,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2820 63),(R (R Z6355 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R (R Z7213 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4781,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2084,(R (R Z5401 u106 106) u124 124),Z2084,Z2084⟩,⟨(R u63 Z3036 63),Z6666,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4046,Z7371,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1264 90),(R Z4934 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2509 49),Z5686,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4308 u124 124),(R (R Z7538 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R u90 Z1431 90),Z5070,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2647,(R Z5998 u68 68),Z2647,Z2647⟩,⟨Z3418,(R Z6935 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,Z7108,(R u1 Z39 1)⟩,⟨(R Z886 u26 26),(R Z4676 u107 107),(R Z7727 u94 94),(R Z886 u26 26)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5266 u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2870,(R (R Z6387 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨Z268,Z3828,(R Z7247 u94 94),Z268⟩,⟨Z1071,Z4812,Z1071,Z1071⟩,⟨Z2153,Z5451,Z2153,Z2153⟩,⟨Z3124,(R Z6727 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R Z4110 u76 76),(R Z7440 u94 94),(R u65 Z447 65)⟩,⟨(R u90 Z1328 90),(R (R Z4960 u76 76) u107 107),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u113 Z2532 113),(R Z5737 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R (R Z6830 u68 68) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z692,(R Z4361 u124 124),(R (R Z7561 u24 24) u88 88),Z692⟩,⟨(R Z1496 u94 94),Z5116,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2692 100),Z6063,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3463,Z6963,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,Z7146,(R u1 Z91 1)⟩,⟨Z950,(R Z4734 u76 76),(R Z7752 u104 104),Z950⟩,⟨(R u102 Z1956 102),Z5311,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2920 49),(R Z6526 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3862,(R Z7296 u94 94),(R u102 Z293 102)⟩,⟨(R Z1102 u24 24),(R (R Z4883 u106 106) u107 107),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2330,(R Z5493 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R Z6748 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4162 u106 106),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u90 Z502 90)⟩,⟨Z1356,(R Z5001 u76 76),Z1356,Z1356⟩,⟨(R u49 Z2548 49),(R Z5827 u107 107),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R Z6857 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u94 94),Z4470,(R Z7605 u104 104),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5165 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),Z6130,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3522,(R Z6990 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z158,Z3739,Z7185,Z158⟩,⟨Z978,Z4756,Z7814,Z978⟩,⟨Z1978,(R Z5356 u106 106),Z1978,Z1978⟩,⟨Z2966,Z6570,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R Z7332 u94 94),(R u79 Z343 79)⟩,⟨(R Z1154 u24 24),(R Z4908 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z5606 u124 124),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3209,(R (R Z6768 u68 68) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R Z587 u44 44),Z4212,(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z587 u44 44)⟩,⟨Z1394,(R (R Z5042 u76 76) u107 107),Z1394,Z1394⟩,⟨(R u49 Z2595 49),(R Z5872 u124 124),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3366,Z6891,Z3366,Z3366⟩⟩,⟨⟨(R u79 Z743 79),(R Z4526 u106 106),Z7649,(R u79 Z743 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5193,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2781,Z6219,Z2781,Z2781⟩,⟨Z3575,(R (R Z7039 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3587,Z7052,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4534,(R Z7667 u104 104),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5201 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2793 102),(R (R Z6295 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z166 u36 36),Z3756,(R Z7195 u104 104),(R Z166 u36 36)⟩,⟨Z986,Z4765,(R Z7830 u104 104),Z986⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5366 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2987 u26 26),Z6594,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z354,Z3982,(R Z7345 u94 94),Z354⟩,⟨(R Z1177 u88 88),(R (R Z4919 u76 76) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R Z5636 u106 106) u124 124),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3220,(R (R (R Z6779 u24 24) u68 68) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z618,Z4254,(R (R (R Z7524 u24 24) u88 88) u104 104),Z618⟩,⟨Z1403,(R (R Z5054 u76 76) u124 124),Z1403,Z1403⟩,⟨Z2619,(R Z5963 u68 68),Z2619,Z2619⟩,⟨Z3380,(R (R Z6903 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3618,(R (R Z7086 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4646,(R Z7703 u94 94),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1782,Z5246,Z1782,Z1782⟩,⟨(R u127 Z2840 127),(R (R Z6363 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,Z7228,(R u65 Z227 65)⟩,⟨Z1039,Z4787,Z1039,Z1039⟩,⟨(R (R Z2130 u106 106) u107 107),Z5411,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3073,Z6702,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z411 1),(R Z4060 u76 76),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u1 Z411 1)⟩,⟨Z1273,(R Z4940 u76 76),Z1273,Z1273⟩,⟨(R u49 Z2515 49),(R Z5693 u107 107),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),(R Z6814 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,Z4322,(R (R Z7544 u24 24) u88 88),Z669⟩,⟨Z1454,(R Z5081 u106 106),Z1454,Z1454⟩,⟨(R Z2668 u36 36),(R Z6013 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3437,(R (R Z6950 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R (R Z7121 u94 94) u104 104),(R u1 Z44 1)⟩,⟨(R u90 Z904 90),Z4698,Z7738,(R u90 Z904 90)⟩,⟨(R Z1894 u38 38),(R (R Z5292 u106 106) u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2884 u24 24),(R (R Z6398 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z273 u38 38),Z3842,Z7256,(R Z273 u38 38)⟩,⟨Z1081,Z4837,Z1081,Z1081⟩,⟨(R Z2159 u44 44),(R Z5458 u107 107),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3137 63),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z459,Z4124,Z7450,Z459⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z4979 u76 76),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u113 Z2537 113),(R Z5745 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R (R Z6838 u68 68) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z697,Z4426,(R (R Z7566 u24 24) u88 88),Z697⟩,⟨Z1504,(R Z5131 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2707 49),(R Z6075 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,(R Z6971 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z7156 u104 104),(R u1 Z104 1)⟩,⟨Z961,(R Z4740 u76 76),Z7758,Z961⟩,⟨(R u102 Z1967 102),(R Z5321 u107 107),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2940 113),(R Z6541 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u15 Z309 15)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4891 u107 107),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2345 u111 111),Z5500,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3194,(R Z6755 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z519 15),Z4170,(R (R Z7506 u24 24) u88 88),(R u15 Z519 15)⟩,⟨Z1369,(R Z5009 u76 76),Z1369,Z1369⟩,⟨(R u113 Z2569 113),(R (R Z5842 u106 106) u107 107),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,(R (R Z6866 u68 68) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),(R Z4488 u106 106),Z7627,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5172 u106 106) u107 107),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2755,Z6174,Z2755,Z2755⟩,⟨Z3531,Z6998,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,Z7067,(R u1 Z9 1)⟩,⟨Z758,(R Z4545 u124 124),Z7677,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5207,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2799 102),Z6319,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3769,(R (R Z7205 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z1000,Z4769,Z7849,Z1000⟩,⟨(R Z2029 u111 111),(R Z5371 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u90 Z2998 90),Z6623,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z366,Z4006,(R Z7352 u94 94),Z366⟩,⟨Z1235,(R Z4924 u76 76),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5650 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3227 u94 94),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z633 15),Z4272,(R (R Z7529 u24 24) u88 88),(R u15 Z633 15)⟩,⟨Z1413,Z5058,Z1413,Z1413⟩,⟨(R u113 Z2624 113),(R Z5978 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,(R Z6910 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R (R Z7091 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4661 u106 106),(R (R Z7712 u94 94) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5256 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2849 127),(R (R Z6371 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3814,Z7235,(R u65 Z238 65)⟩,⟨Z1053,Z4798,Z1053,Z1053⟩,⟨(R Z2135 u107 107),Z5432,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3086,(R Z6718 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),(R Z4076 u76 76),(R (R Z7407 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1287,(R (R Z4950 u76 76) u124 124),Z1287,Z1287⟩,⟨(R u113 Z2525 113),(R Z5726 u107 107),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),(R Z6821 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,(R Z4342 u106 106),(R (R (R Z7549 u24 24) u88 88) u104 104),Z682⟩,⟨Z1470,Z5090,Z1470,Z1470⟩,⟨(R Z2672 u36 36),Z6031,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3452,(R (R Z6955 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7133,(R u65 Z68 65)⟩,⟨Z913,Z4708,Z7744,Z913⟩,⟨(R u102 Z1900 102),(R Z5297 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6470,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z283 102),Z3848,Z7279,(R u102 Z283 102)⟩,⟨Z1085,Z4851,Z1085,Z1085⟩,⟨Z2300,Z5463,Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z6740 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z474,Z4138,(R (R Z7491 u24 24) u88 88),Z474⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z4986 u76 76),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2541,(R (R Z5817 u106 106) u107 107),Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z6844 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z708,(R Z4448 u107 107),(R Z7586 u94 94),Z708⟩,⟨Z1514,Z5137,Z1514,Z1514⟩,⟨(R u49 Z2719 49),Z6095,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,Z6980,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z7167,(R u65 Z129 65)⟩,⟨Z966,(R Z4746 u76 76),Z7766,Z966⟩,⟨(R (R u102 Z1971 102) u104 104),Z5341,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2952 113),Z6554,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u15 Z320 15)⟩,⟨(R Z1127 u94 94),Z4897,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2355,(R Z5508 u124 124),Z2355,Z2355⟩,⟨Z3198,(R Z6760 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),(R Z4184 u124 124),(R (R Z7511 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1382,(R (R Z5030 u76 76) u107 107),Z1382,Z1382⟩,⟨(R u113 Z2573 113),(R (R Z5850 u106 106) u124 124),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R Z6878 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z733 15),Z4496,(R Z7634 u94 94),(R u15 Z733 15)⟩,⟨Z1618,(R Z5178 u107 107),Z1618,Z1618⟩,⟨Z2768,(R Z6190 u94 94),Z2768,Z2768⟩,⟨Z3542,Z7015,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R Z7075 u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4550,(R Z7691 u94 94),(R u15 Z763 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5217,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2811 63),(R (R Z6350 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3787,(R (R Z7209 u24 24) u88 88),(R u1 Z207 1)⟩,⟨(R Z1018 u88 88),Z4776,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5397 u106 106) u107 107),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3024 63),(R Z6647 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4026 u107 107),Z7358,(R Z378 u24 24)⟩,⟨(R Z1259 u26 26),(R (R Z4930 u76 76) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z5660,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u63 Z3233 63),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4294,(R (R Z7535 u24 24) u88 88),(R u79 Z646 79)⟩,⟨(R Z1420 u26 26),(R Z5066 u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2635 113),(R Z5991 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3413,Z6922,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z7097,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4669 u106 106),(R (R Z7717 u94 94) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5262 u107 107),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2859,(R (R Z6378 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z249,Z3823,(R Z7244 u94 94),Z249⟩,⟨Z1064,Z4808,Z1064,Z1064⟩,⟨Z2144,(R Z5447 u106 106),Z2144,Z2144⟩,⟨(R Z3095 u44 44),(R Z6722 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4098 u76 76) u107 107),(R Z7423 u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1322 90),(R Z4955 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2529 113),(R Z5733 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),(R Z6826 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,Z4357,(R (R Z7554 u24 24) u88 88),Z689⟩,⟨Z1493,Z5099,Z1493,Z1493⟩,⟨(R u100 Z2683 100),(R (R Z6046 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3458,(R Z6960 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3690,Z7139,(R Z87 u68 68)⟩,⟨Z941,(R Z4730 u124 124),(R Z7748 u104 104),Z941⟩,⟨Z1911,Z5304,Z1911,Z1911⟩,⟨Z2912,(R (R Z6507 u94 94) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z289 102),Z3859,Z7291,(R u102 Z289 102)⟩,⟨Z1095,Z4856,Z1095,Z1095⟩,⟨Z2319,(R Z5489 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z6745 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4148,(R (R Z7498 u24 24) u88 88),(R Z484 u26 26)⟩,⟨Z1345,(R Z4991 u76 76),Z1345,Z1345⟩,⟨(R u49 Z2545 49),(R Z5822 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z6848 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R Z718 u94 94),(R Z4462 u124 124),Z7594,(R Z718 u94 94)⟩,⟨(R Z1522 u26 26),Z5145,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2733 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3512,(R (R Z6985 u94 94) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z147,Z3733,(R Z7177 u94 94),Z147⟩,⟨Z972,Z4751,(R Z7800 u104 104),Z972⟩,⟨(R u102 Z1975 102),Z5351,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2958 113),Z6562,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R (R Z7319 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1142,(R Z4904 u76 76),Z1142,Z1142⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5601 u106 106),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3202,(R (R (R Z6765 u24 24) u68 68) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z576,Z4202,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z576⟩,⟨Z1390,(R (R Z5039 u76 76) u106 106),Z1390,Z1390⟩,⟨(R u113 Z2577 113),(R (R Z5855 u107 107) u124 124),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3359,Z6884,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z739 15),Z4512,(R Z7645 u104 104),(R u15 Z739 15)⟩,⟨(R Z1630 u24 24),(R Z5190 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2777 u38 38),Z6210,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3560,Z7031,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R Z7082 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z4626 u107 107),(R Z7696 u94 94),(R u79 Z787 79)⟩,⟨(R Z1737 u38 38),Z5236,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2826 63),(R (R (R Z6357 u24 24) u88 88) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z218,Z3794,(R (R Z7214 u24 24) u88 88),Z218⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4782 u124 124),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2087,(R Z5402 u106 106),Z2087,Z2087⟩,⟨(R u63 Z3037 63),Z6667,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4048,Z7375,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),(R (R Z4935 u76 76) u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2510 49),(R (R Z5687 u106 106) u107 107),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4309,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u79 Z657 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5071 u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2652,(R Z5999 u68 68),Z2652,Z2652⟩,⟨Z3420,(R (R Z6946 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7112,(R u1 Z40 1)⟩,⟨Z887,(R Z4682 u107 107),(R Z7728 u94 94),Z887⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),Z5267,(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨Z2871,(R (R Z6390 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z269 u38 38),Z3829,Z7251,(R Z269 u38 38)⟩,⟨Z1072,Z4827,Z1072,Z1072⟩,⟨Z2154,(R Z5452 u124 124),Z2154,Z2154⟩,⟨(R u63 Z3125 63),(R Z6728 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4116 u76 76) u124 124),(R Z7442 u94 94),(R u65 Z449 65)⟩,⟨(R u90 Z1329 90),(R Z4961 u76 76),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2533 113),(R Z5738 u107 107),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z6832 u68 68) u94 94) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,(R Z4363 u124 124),(R (R Z7562 u24 24) u88 88),Z693⟩,⟨(R Z1497 u94 94),(R Z5125 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2695 u124 124),Z6066,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3464,(R Z6964 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,Z7149,(R u1 Z92 1)⟩,⟨Z951,(R Z4735 u76 76),(R Z7753 u104 104),Z951⟩,⟨(R u102 Z1957 102),(R Z5312 u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2921 49),(R Z6527 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z294,Z3863,Z7299,Z294⟩,⟨Z1108,(R Z4884 u106 106),Z1108,Z1108⟩,⟨Z2331,(R Z5494 u107 107),Z2331,Z2331⟩,⟨Z3175,(R (R (R Z6750 u24 24) u68 68) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4163 u106 106),(R (R Z7502 u24 24) u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨Z1357,(R Z5004 u76 76),Z1357,Z1357⟩,⟨(R u49 Z2549 49),(R Z5837 u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,(R Z6859 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z722 u94 94),Z4472,Z7609,(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5166 u107 107),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),Z6135,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,(R Z6991 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z162,Z3741,Z7186,Z162⟩,⟨Z979,Z4757,Z7815,Z979⟩,⟨Z2001,Z5360,Z2001,Z2001⟩,⟨Z2968,Z6571,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z344 79),Z3930,Z7340,(R u79 Z344 79)⟩,⟨Z1167,(R Z4909 u76 76),Z1167,Z1167⟩,⟨(R u112 Z2377 112),Z5607,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3211,(R Z6769 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R Z588 u44 44),Z4234,(R (R (R Z7520 u24 24) u88 88) u94 94),(R Z588 u44 44)⟩,⟨Z1399,(R (R (R Z5045 u76 76) u107 107) u124 124),Z1399,Z1399⟩,⟨(R u49 Z2596 49),(R Z5954 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3372,(R Z6894 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R Z4528 u106 106),Z7650,(R u79 Z744 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5195,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u102 Z2782 102),Z6226,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3577,Z7043,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R (R Z7054 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),Z4536,(R Z7669 u104 104),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5202 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2795 102),Z6302,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z167 u36 36),Z3763,(R (R Z7202 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z990,(R Z4766 u124 124),Z7837,Z990⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5367 u107 107),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2989 u26 26),Z6607,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z357,Z3986,(R Z7349 u94 94),Z357⟩,⟨(R Z1179 u88 88),(R Z4920 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z5637 u106 106),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3224,(R Z6783 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z620 15),Z4262,(R (R Z7525 u24 24) u88 88),(R u15 Z620 15)⟩,⟨Z1404,(R Z5055 u76 76),Z1404,Z1404⟩,⟨(R u113 Z2621 113),(R Z5970 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,Z6905,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R (R Z7087 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4648,(R (R Z7705 u94 94) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),Z5247,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2841 127),(R (R Z6366 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R Z7231 u104 104),(R u65 Z232 65)⟩,⟨Z1048,Z4788,Z1048,Z1048⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5415 u124 124),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3075,(R Z6713 u68 68),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z414 1),(R Z4062 u76 76),(R (R Z7401 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1274,(R Z4941 u76 76),Z1274,Z1274⟩,⟨(R u49 Z2518 49),Z5706,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),(R Z6816 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4326,(R (R Z7545 u24 24) u88 88),Z671⟩,⟨Z1464,(R Z5082 u107 107),Z1464,Z1464⟩,⟨Z2669,(R Z6015 u68 68),Z2669,Z2669⟩,⟨Z3439,(R (R Z6951 u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R Z7126 u94 94),(R u1 Z45 1)⟩,⟨(R u90 Z905 90),(R Z4702 u124 124),Z7740,(R u90 Z905 90)⟩,⟨(R Z1896 u38 38),(R Z5293 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2886,(R (R Z6399 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z275,Z3843,(R Z7265 u104 104),Z275⟩,⟨Z1082,Z4838,Z1082,Z1082⟩,⟨(R Z2212 u44 44),Z5459,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3139 63),(R Z6736 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z460,Z4126,Z7451,Z460⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z4980 u76 76),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u113 Z2538 113),(R Z5750 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R Z6840 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z702,Z4428,Z7568,Z702⟩,⟨Z1508,(R Z5132 u107 107),Z1508,Z1508⟩,⟨(R u49 Z2712 49),Z6079,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3491,Z6972,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R Z7157 u104 104),(R u65 Z126 65)⟩,⟨Z963,(R Z4743 u76 76),Z7763,Z963⟩,⟨(R u102 Z1968 102),(R Z5325 u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2943 113),(R Z6542 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3874,(R (R Z7310 u24 24) u88 88),(R u15 Z315 15)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z4892 u107 107) u124 124),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2347 u111 111),(R Z5501 u124 124),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3195,(R Z6756 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z529 15),Z4172,(R (R Z7508 u24 24) u88 88),(R u15 Z529 15)⟩,⟨Z1375,(R (R Z5010 u76 76) u124 124),Z1375,Z1375⟩,⟨(R u113 Z2570 113),(R Z5844 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3327,(R Z6870 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),(R Z4490 u107 107),Z7628,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2757,(R (R Z6178 u24 24) u88 88),Z2757,Z2757⟩,⟨Z3536,Z6999,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R (R Z7068 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4546 u124 124),Z7684,(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5214,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2801,Z6326,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z200 1),Z3771,(R (R Z7206 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1005,Z4771,Z7850,Z1005⟩,⟨Z2040,Z5372,Z2040,Z2040⟩,⟨(R u90 Z3009 90),(R Z6639 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z371,Z4008,Z7353,Z371⟩,⟨Z1248,(R Z4925 u76 76),Z1248,Z1248⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5651,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3228 u94 94),(R (R (R Z6796 u24 24) u68 68) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4286 u106 106),(R (R Z7530 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1414,Z5060,Z1414,Z1414⟩,⟨(R u113 Z2632 113),(R Z5982 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3405,Z6914,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R (R Z7092 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4663 u106 106),(R (R Z7714 u94 94) u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1797 100),Z5257,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2850 127),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R Z7238 u94 94),(R u65 Z239 65)⟩,⟨Z1057,Z4801,Z1057,Z1057⟩,⟨Z2141,(R Z5436 u106 106),Z2141,Z2141⟩,⟨(R Z3092 u44 44),(R Z6719 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z429,(R Z4078 u76 76),(R (R Z7408 u24 24) u88 88),Z429⟩,⟨(R u90 Z1316 90),(R Z4951 u76 76),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u113 Z2526 113),(R Z5730 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),(R (R Z6822 u68 68) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z683,(R Z4343 u106 106),(R (R (R Z7550 u24 24) u88 88) u104 104),Z683⟩,⟨Z1471,Z5091,Z1471,Z1471⟩,⟨(R Z2673 u36 36),Z6034,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3454,(R (R Z6956 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,Z7134,(R u65 Z69 65)⟩,⟨Z917,(R Z4722 u124 124),Z7745,Z917⟩,⟨(R u102 Z1901 102),(R Z5300 u107 107),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6487,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z286 102),Z3849,Z7282,(R u102 Z286 102)⟩,⟨Z1086,(R Z4852 u106 106),Z1086,Z1086⟩,⟨Z2312,(R Z5481 u106 106),Z2312,Z2312⟩,⟨(R u127 Z3153 127),(R (R Z6741 u68 68) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4140,(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z480 u26 26)⟩,⟨Z1341,(R Z4988 u76 76),Z1341,Z1341⟩,⟨(R u49 Z2542 49),(R Z5818 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6845 u68 68),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z710,Z4450,(R Z7590 u104 104),Z710⟩,⟨Z1515,Z5140,Z1515,Z1515⟩,⟨(R u113 Z2727 113),Z6102,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R Z6982 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,Z7169,(R u65 Z130 65)⟩,⟨Z967,(R Z4748 u76 76),Z7767,Z967⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5345 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2953 113),Z6555,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R (R Z7316 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z4901 u124 124),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2358,Z5587,Z2358,Z2358⟩,⟨Z3199,(R Z6761 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4186,(R (R (R Z7512 u24 24) u88 88) u94 94),(R (R Z562 u76 76) u107 107)⟩,⟨Z1387,(R (R Z5034 u76 76) u124 124),Z1387,Z1387⟩,⟨(R u113 Z2574 113),(R Z5851 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3353,(R Z6880 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z734 15),Z4502,(R Z7635 u94 94),(R u15 Z734 15)⟩,⟨(R Z1627 u24 24),(R (R Z5181 u107 107) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2774 u38 38),Z6194,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3553,(R Z7018 u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3603,Z7076,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4552,(R Z7693 u94 94),(R u15 Z764 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5220 u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z6353 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3791,(R (R Z7211 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4777 u106 106),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z5398 u106 106),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u63 Z3025 63),Z6658,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4030,Z7360,(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1260 u26 26),(R (R Z4931 u76 76) u107 107),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z5661 u124 124),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨(R u63 Z3234 63),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4302,(R (R Z7536 u24 24) u88 88),(R u79 Z647 79)⟩,⟨(R u90 Z1421 90),(R Z5067 u107 107),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2636 113),(R Z5994 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3415,(R (R Z6932 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7099,(R u1 Z37 1)⟩,⟨Z864,(R Z4671 u106 106),(R Z7719 u94 94),Z864⟩,⟨(R u100 Z1847 100),Z5263,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2860,(R (R Z6379 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z261,Z3826,(R Z7245 u94 94),Z261⟩,⟨Z1069,Z4810,Z1069,Z1069⟩,⟨Z2145,(R Z5448 u107 107),Z2145,Z2145⟩,⟨(R Z3096 u44 44),(R Z6723 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4100 u76 76) u107 107),Z7432,(R u65 Z441 65)⟩,⟨(R u90 Z1323 90),(R Z4958 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2530 113),(R Z5735 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z6827 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,Z4358,(R (R Z7555 u24 24) u88 88),Z690⟩,⟨(R Z1494 u94 94),(R Z5100 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u100 Z2685 100),(R (R Z6047 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3460,Z6961,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,Z7144,(R u1 Z89 1)⟩,⟨Z948,(R Z4732 u124 124),(R Z7750 u104 104),Z948⟩,⟨Z1923,(R Z5305 u124 124),Z1923,Z1923⟩,⟨(R u49 Z2914 49),(R Z6510 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3860,Z7292,(R u102 Z291 102)⟩,⟨Z1096,(R Z4857 u124 124),Z1096,Z1096⟩,⟨Z2326,(R Z5491 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R Z6746 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4158,(R (R Z7499 u24 24) u88 88),(R Z485 u26 26)⟩,⟨Z1350,(R (R Z4995 u76 76) u106 106),Z1350,Z1350⟩,⟨(R u49 Z2546 49),(R Z5823 u107 107),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z6852 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z719,(R Z4464 u124 124),Z7595,Z719⟩,⟨(R Z1525 u26 26),(R Z5146 u124 124),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2738 113),Z6119,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z6988 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z149,Z3735,Z7178,Z149⟩,⟨Z973,Z4752,Z7804,Z973⟩,⟨(R (R u102 Z1976 102) u104 104),Z5352,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2961,Z6563,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z3883,Z7324,(R u79 Z340 79)⟩,⟨Z1148,(R Z4905 u76 76),Z1148,Z1148⟩,⟨(R (R Z2372 u38 38) u48 48),Z5603,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3203,(R Z6766 u68 68),Z3203,Z3203⟩⟩,⟨⟨Z579,Z4206,(R (R (R Z7516 u24 24) u88 88) u94 94),Z579⟩,⟨Z1392,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1392,Z1392⟩,⟨Z2593,(R Z5856 u107 107),Z2593,Z2593⟩,⟨Z3363,(R (R Z6887 u24 24) u88 88),Z3363,Z3363⟩⟩,⟨⟨(R u15 Z741 15),Z4522,Z7646,(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),Z5191,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2778 u38 38),Z6211,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3561,Z7032,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R (R Z7083 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4630,(R Z7697 u94 94),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5240 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2829,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z221 65),Z3795,Z7215,(R u65 Z221 65)⟩,⟨Z1023,Z4783,Z1023,Z1023⟩,⟨Z2096,(R Z5405 u107 107),Z2096,Z2096⟩,⟨(R u127 Z3057 127),Z6670,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4050 u76 76),Z7387,(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1267 90),(R Z4936 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2511 49),(R Z5690 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4310,(R (R Z7540 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1447,Z5072,Z1447,Z1447⟩,⟨Z2656,(R (R Z6002 u68 68) u104 104),Z2656,Z2656⟩,⟨Z3432,(R (R Z6947 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7114,(R u1 Z41 1)⟩,⟨(R Z888 u26 26),(R (R Z4688 u107 107) u124 124),(R Z7729 u94 94),(R Z888 u26 26)⟩,⟨Z1871,(R Z5285 u106 106),Z1871,Z1871⟩,⟨Z2873,(R (R Z6391 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R Z270 u38 38),Z3830,Z7253,(R Z270 u38 38)⟩,⟨Z1074,(R Z4831 u106 106),Z1074,Z1074⟩,⟨Z2155,Z5453,Z2155,Z2155⟩,⟨(R u63 Z3126 63),(R Z6730 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4118 u76 76),Z7445,(R u65 Z450 65)⟩,⟨(R u90 Z1330 90),(R Z4963 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2534 113),(R Z5740 u107 107),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R (R Z6835 u68 68) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,Z4366,(R (R Z7563 u24 24) u88 88),Z694⟩,⟨Z1499,Z5126,Z1499,Z1499⟩,⟨Z2700,Z6067,Z2700,Z2700⟩,⟨Z3465,Z6967,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,Z7151,(R u1 Z100 1)⟩,⟨Z952,(R Z4736 u76 76),Z7755,Z952⟩,⟨(R u102 Z1958 102),Z5315,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2929 49),Z6534,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z300,Z3864,Z7305,Z300⟩,⟨Z1109,(R Z4886 u106 106),Z1109,Z1109⟩,⟨(R Z2342 u111 111),(R Z5496 u107 107),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3177,(R Z6752 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4164 u106 106),(R (R Z7503 u24 24) u88 88),Z512⟩,⟨Z1363,(R (R Z5005 u76 76) u106 106),Z1363,Z1363⟩,⟨(R u49 Z2550 49),(R (R Z5838 u106 106) u107 107),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3323,(R Z6860 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R Z723 u94 94),Z4482,Z7610,(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5167,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),Z6139,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,(R Z6994 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3745,Z7187,(R Z163 u36 36)⟩,⟨Z980,(R Z4761 u106 106),(R Z7822 u104 104),Z980⟩,⟨Z2002,(R Z5361 u124 124),Z2002,Z2002⟩,⟨Z2971,(R Z6574 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z346 79),(R Z3974 u76 76),Z7341,(R u79 Z346 79)⟩,⟨Z1168,(R Z4910 u76 76),Z1168,Z1168⟩,⟨(R u112 Z2378 112),(R Z5630 u124 124),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3214,(R Z6770 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R Z589 u44 44),Z4236,(R (R (R Z7521 u24 24) u88 88) u94 94),(R Z589 u44 44)⟩,⟨Z1400,(R (R Z5046 u76 76) u107 107),Z1400,Z1400⟩,⟨(R u49 Z2597 49),(R Z5955 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,Z6895,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),(R Z4529 u107 107),Z7651,(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z5196,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u102 Z2787 102),(R (R Z6238 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3578,(R Z7046 u104 104),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36767 ok36767)
