import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s26665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855364976076177129488) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 109963242962996) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089988771729391762) (lf 122608700391484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056415) (lf 107757508788266) (lf 2056415) (lf 2056415))) (node (node (lf 1138699) (lf 12885426200) (lf 1138699) (lf 1138699)) (node (lf 16443187381) (lf 9298059838636526469184) (lf 16443187381) (lf 16443187381)) (node (lf 1008927827197264028) (lf 6567707497755597504520) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3408159) (lf 1098979471933669432) (lf 3408159) (lf 3408159))) (node (node (lf 15944596496403) (lf 8264979100320919928860) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564859) (lf 123159127523406) (lf 1564859) (lf 1564859)) (node (lf 137454927306954) (lf 882786895388639244) (lf 137454927306954) (lf 137454927306954)) (lf 3227987)) (node (node (lf 85835946946058649289785356) (lf 927847081589604392) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14564270279) (lf 1004393986301149204) (lf 14564270279) (lf 14564270279)) (node (lf 2023667) (lf 801722104780570644) (lf 2023667) (lf 2023667)) (lf 16107044899))) (node (node (node (lf 872488965) (lf 864776894657298456) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 8855419039062914973748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061472918) (lf 972885278027612228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249050849) (lf 9002839868166017318962) (lf 17249050849) (lf 17249050849))) (node (node (lf 1171471) (lf 123158993305624) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 8855401031261475225664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537232) (lf 1098953083654062088) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3227955) (lf 134148203872316) (lf 3227955) (lf 3227955))) (node (node (lf 1237015) (lf 8855337961075482624028) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 138553498501216) (lf 1614019) (lf 1614019)) (node (lf 16175194347) (lf 1098976173398310924) (lf 16175194347) (lf 16175194347)) (lf 3318163)) (node (node (lf 221199) (lf 981897974504865832) (lf 221199) (lf 221199)) (node (lf 129206375243915) (lf 1099000914557960212) (lf 129206375243915) (lf 129206375243915)) (node (lf 2007225) (lf 7453367392674450538516) (lf 2007225) (lf 2007225)) (lf 7600761199080276983824))) (node (node (node (lf 2617434119) (lf 123151745089560) (lf 2617434119) (lf 2617434119)) (node (lf 92487031301390908245950482) (lf 8265042165009354391606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357961242) (lf 122609640030288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 7969939293626715226162) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 819740897712603164) (lf 1187857) (lf 1187857)) (node (lf 106115288719541) (lf 117661166649416) (lf 106115288719541) (lf 106115288719541)) (node (lf 942187) (lf 8117396129536604045320) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 972886377069412422) (lf 3350935) (lf 3350935))) (node (node (lf 31337759285257) (lf 8265105201110486532124) (lf 31337759285257) (lf 31337759285257)) (node (lf 47834058006599) (lf 1004410478170505224) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990771) (lf 1098986069003108364) (lf 1990771) (lf 1990771)) (lf 3285391)) (node (node (lf 1564815) (lf 918836590242381870) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465414) (lf 122608700391466) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250203) (lf 990873289130475540) (lf 16846250203) (lf 16846250203)) (lf 7379508356586416799760))) (node (node (node (lf 40134926016521) (lf 864791188308672536) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538930286643) (lf 9298059835337991585850) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718605853) (lf 1004423677678944344) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522833) (lf 7969876246530466807864) (lf 3522833) (lf 3522833))) (node (node (lf 3422724115) (lf 7084360458003596869660) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311931) (lf 14362968150) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892519) (lf 9002893888271801679880) (lf 1892519) (lf 1892519)) (node (lf 3227975) (lf 990910672525819992) (lf 3227975) (lf 3227975))) (node (node (lf 10537361547) (lf 837769590141796392) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 122607894986764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007157) (lf 801722100888190996) (lf 2007157) (lf 2007157)) (lf 3416479)) (node (node (lf 15100813469) (lf 131953073193006) (lf 15100813469) (lf 15100813469)) (node (lf 62128917192777) (lf 1004421476105519154) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754468946140) (lf 1098969576328790054) (lf 140754468946140) (lf 140754468946140)) (lf 8855301925681393827856)))) (node (node (node (node (lf 90119) (lf 123154966773776) (lf 90119) (lf 90119)) (node (lf 126455515504774) (lf 9298059832039456702516) (lf 126455515504774) (lf 126455515504774)) (node (lf 65426781003799) (lf 6375997500) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023615) (lf 108857020432426) (lf 2023615) (lf 2023615))) (node (node (lf 5033517067) (lf 1080969471201902616) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 1080976073640771648) (lf 1499191) (lf 1499191)) (node (lf 1135030266232406172) (lf 666607517010395144) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3375401) (lf 990899676335603772) (lf 3375401) (lf 3375401))) (node (node (lf 10182728842672787832836) (lf 918839887569354780) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738222010401) (lf 8265123242996786741326) (lf 35738222010401) (lf 35738222010401)) (node (lf 1639371844329750628) (lf 1098959680723648524) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3473751)) (node (node (lf 121506572230805) (lf 1135012667535654952) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490495625) (lf 105013293056020) (lf 13490495625) (lf 13490495625)) (node (lf 16577880279) (lf 7305739396888977145876) (lf 16577880279) (lf 16577880279)) (lf 810727101253746704))) (node (node (node (lf 4630618117) (lf 963856087935844376) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 918836590779252790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348761) (lf 122608700719172) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105537) (lf 97863783120946) (lf 2105537) (lf 2105537))) (node (node (lf 5301739535) (lf 1080977167783411736) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 9298167925027583557696) (lf 1515577) (lf 1515577)) (node (lf 106390194929471083827036192) (lf 801715505831755784) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3424565) (lf 1098999263142838332) (lf 3424565) (lf 3424565))) (node (node (lf 5838675991) (lf 981896879422521372) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 9298167937122211463254) (lf 1613893) (lf 1613893)) (node (lf 16040943791) (lf 972878680487821324) (lf 16040943791) (lf 16040943791)) (lf 3473761)) (node (node (lf 1319067) (lf 14362001448) (lf 1319067) (lf 1319067)) (node (lf 129207314768011) (lf 860288695038050342) (lf 129207314768011) (lf 129207314768011)) (node (lf 1777849) (lf 891794095449096212) (lf 1777849) (lf 1777849)) (lf 9297861653864642740240))) (node (node (node (lf 11208302727) (lf 1080959575597105176) (lf 11208302727) (lf 11208302727)) (node (lf 133602945179827) (lf 123157516910646) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139083) (lf 122610311200848) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293449) (lf 1098976173398786098) (lf 3293449) (lf 3293449))) (node (node (lf 18143082815497) (lf 927827290380107804) (lf 18143082815497) (lf 18143082815497)) (node (lf 105565532897460) (lf 138551887888456) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990891) (lf 891787497708158984) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 972888576092667978) (lf 3473729) (lf 3473729))) (node (node (lf 84626873552489231146975240) (lf 9298167905236374257692) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 98531217785703672605851654) (lf 972852292678778888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255332403) (lf 118753162035212) (lf 8255332403) (lf 8255332403)) (lf 3506545)) (node (node (lf 2214830105) (lf 7896071250339426730030) (lf 2214830105) (lf 2214830105)) (node (lf 113813078204559) (lf 122610311200810) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072701) (lf 801731998506172454) (lf 2072701) (lf 2072701)) (lf 8855247882485865283600))) (node (node (node (lf 79791760605864921497911300) (lf 1008906378532012056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325524299827) (lf 117660227125306) (lf 64325524299827) (lf 64325524299827)) (node (lf 12839492374438441861148) (lf 1099000919389798492) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3293461) (lf 7969885253729721565240) (lf 3293461) (lf 3293461))) (node (node (lf 5570453523) (lf 8043591149838238384156) (lf 5570453523) (lf 5570453523)) (node (lf 35738221977629) (lf 16913105020) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781927) (lf 945830694042075144) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 14698111123) (lf 927841584031383592) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 122608700391436) (lf 40136939708425) (lf 40136939708425)) (node (lf 1675403390463279156) (lf 909808493555695636) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 3506559)) (node (node (lf 319523) (lf 100067638165556) (lf 319523) (lf 319523)) (node (lf 12396716473473078722576) (lf 101159298105400) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1056887) (lf 972875381952888874) (lf 1056887) (lf 1056887)) (lf 109960827043856)))) (node (node (node (node (lf 1106053) (lf 9298122862643030704144) (lf 1106053) (lf 1106053)) (node (lf 1333096278779019272) (lf 8265069185507607035956) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 119311441748119) (lf 122610311200828) (lf 119311441748119) (lf 119311441748119)) (node (lf 8658067569) (lf 7248412714) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944059559947) (lf 13422362648) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957927) (lf 8855365002464456196160) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 6789149491433807593480) (lf 778327) (lf 778327)) (node (lf 3162411) (lf 108857020432444) (lf 3162411) (lf 3162411))) (node (node (lf 10182836931263069331460) (lf 8265006121918684200988) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11806492703664705601568) (lf 119861129461846) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1957999) (lf 5369053196) (lf 1957999) (lf 1957999)) (lf 3293529)) (node (node (lf 990879889489084564) (lf 1008916274136809512) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175256455500754599946) (lf 1004411578487455764) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577650871) (lf 9002839851673342902292) (lf 16577650871) (lf 16577650871)) (lf 927820693310210064))) (node (node (node (lf 13221568645) (lf 98959536488472) (lf 13221568645) (lf 13221568645)) (node (lf 1581201) (lf 918839889314185270) (lf 1581201) (lf 1581201)) (node (lf 1549291054346862616) (lf 122608834707526) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3187075) (lf 882803390747803698) (lf 3187075) (lf 3187075))) (node (node (lf 11745239183) (lf 15033171992) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558569) (lf 963882483865796680) (lf 35737953558569) (lf 35737953558569)) (node (lf 1013431976714764448) (lf 9002812823478508863496) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326265) (lf 891820485607211076) (lf 3326265) (lf 3326265))) (node (node (lf 14429642899) (lf 7896134290838605381660) (lf 14429642899) (lf 14429642899)) (node (lf 11953940559313576148996) (lf 122604673646600) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855513644349823500462) (lf 107756703416332) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162467)) (node (node (lf 1826977) (lf 16912449576) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 122606687223846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389615675) (lf 945837291111841812) (lf 8389615675) (lf 8389615675)) (lf 900799095143464976))) (node (node (node (lf 11208417415) (lf 112162266054680) (lf 11208417415) (lf 11208417415)) (node (lf 102816619585683) (lf 8855401025763917086774) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855771) (lf 134153237332048) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244301) (lf 101160438956088) (lf 3244301) (lf 3244301))) (node (node (lf 10035389081661512728588) (lf 6641611578635998052380) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 94905178124558541550600218) (lf 8855446071655795523656) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 972852292208787464) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 115455969345616) (lf 3178821) (lf 3178821))) (node (node (lf 84628054252200188107210760) (lf 11677319208) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 113812943986823) (lf 122604674187272) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443662547) (lf 972892974139195404) (lf 16443662547) (lf 16443662547)) (lf 3277173)) (node (node (lf 2214797329) (lf 109962840309806) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998018190) (lf 122607492366386) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68726792364093) (lf 882796790993616934) (lf 68726792364093) (lf 68726792364093)) (lf 918836588229115920))) (node (node (node (lf 110510650499207) (lf 900822184887795736) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325255864341) (lf 9298167921729048674362) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709890977949) (lf 828737101985054728) (lf 123709890977949) (lf 123709890977949)) (node (lf 3424537) (lf 972878680488017976) (lf 3424537) (lf 3424537))) (node (node (lf 14161191059) (lf 7084369465202851627036) (lf 14161191059) (lf 14161191059)) (node (lf 11658630518499585720348) (lf 1008926176989413466) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1974473) (lf 9002956938666584981512) (lf 1974473) (lf 1974473)) (lf 3293515)) (node (node (lf 8043618171440365453450) (lf 1135007169977434152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933703852101) (lf 122609640030220) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443662517) (lf 81371108556820) (lf 16443662517) (lf 16443662517)) (lf 810733699330375708)) (node (node (lf 1474692) (lf 102266661453876) (lf 1474692) (lf 1474692)) (node (lf 12470512453668972421186) (lf 1004410481391730744) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 115457138689183988937637950) (lf 101160438923306) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 927853683088670736)))) (node (node (node (node (lf 1204359) (lf 85764591550488) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 1004411581708681284) (lf 135804116066455) (lf 135804116066455)) (node (lf 8657969217) (lf 134148204101674) (lf 8657969217) (lf 8657969217))) (node (node (lf 1206973497100812292) (lf 1135017065582231576) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 100617327796375) (lf 123158187999296) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 882780298319052808) (lf 1827031) (lf 1827031)) (node (lf 3359023) (lf 115454224498748) (lf 3359023) (lf 3359023))) (node (node (lf 85771907383428) (lf 109961632350236) (lf 85771907383428) (lf 85771907383428)) (node (lf 565315) (lf 123159932829786) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 882803388063301644) (lf 7584210991) (lf 7584210991)) (lf 3539291)) (node (node (lf 270363) (lf 123158993305640) (lf 270363) (lf 270363)) (node (lf 129206509478091) (lf 972882532805312532) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023609) (lf 972858889278554132) (lf 2023609) (lf 2023609)) (lf 1134986279256260624))) (node (node (node (lf 1105927) (lf 109955994943512) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 8855301946572114755638) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 1004423676470984774) (lf 15101272265) (lf 15101272265)) (node (lf 3285391) (lf 945853783786258482) (lf 3285391) (lf 3285391))) (node (node (lf 11745222791) (lf 1080987063388209176) (lf 11745222791) (lf 11745222791)) (node (lf 35737953542169) (lf 113263120072776) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 7453313342881852227592) (lf 843877) (lf 843877)) (node (lf 3473723) (lf 945863681135755332) (lf 3473723) (lf 3473723))) (node (node (lf 963870385950048390) (lf 119857237147676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 918844288368394372) (lf 74771019038728) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1657395039200723024) (lf 7248248844) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3244397)) (node (node (lf 1826971) (lf 8264952088618760306734) (lf 1826971) (lf 1826971)) (node (lf 120960038027460) (lf 122607492284458) (lf 120960038027460) (lf 120960038027460)) (node (lf 16980599003) (lf 1098959680724140052) (lf 16980599003) (lf 16980599003)) (lf 1008885487810969616))) (node (node (node (lf 1122313) (lf 1008905279020367896) (lf 1122313) (lf 1122313)) (node (lf 1089971177462849682) (lf 105565599039546) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9224371956382669815962) (lf 1004421478253002834) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375377) (lf 1098979471933276216) (lf 3375377) (lf 3375377))) (node (node (lf 10805715081) (lf 95667980976156) (lf 10805715081) (lf 10805715081)) (node (lf 1126004372998078618) (lf 963883583645859918) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 7305793433487435923464) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 1098997064119550032) (lf 3293509) (lf 3293509))) (node (node (lf 6107127827) (lf 112162266054696) (lf 6107127827) (lf 6107127827)) (node (lf 8486466157489772093634) (lf 122605478772748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846315731) (lf 1098997064119549964) (lf 16846315731) (lf 16846315731)) (lf 3449251)) (node (node (lf 6509830161) (lf 113261375242286) (lf 6509830161) (lf 6509830161)) (node (lf 44535523123217) (lf 97862910869554) (lf 44535523123217) (lf 44535523123217)) (node (lf 139105067245789) (lf 882796793678037030) (lf 139105067245789) (lf 139105067245789)) (lf 7600923328666862616592))) (node (node (node (lf 900799099506311300) (lf 1135009369000722456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170901) (lf 109964048269376) (lf 12148170901) (lf 12148170901)) (node (lf 139103322218701) (lf 990866690986311688) (lf 139103322218701) (lf 139103322218701)) (node (lf 3391773) (lf 972878681830260792) (lf 3391773) (lf 3391773))) (node (node (lf 14161240211) (lf 7084387479601361141788) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 1135030265090900064) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 81366679191564) (lf 7315742763) (lf 7315742763)) (lf 3490127)) (node (node (lf 33537050976269) (lf 1008908577555300392) (lf 33537050976269) (lf 33537050976269)) (node (lf 12101460473106039095304) (lf 12818677772) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2023543) (lf 7231925398996240449556) (lf 2023543) (lf 2023543)) (lf 1671363)) (node (node (lf 30239321546759) (lf 105565196386356) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410953375891) (lf 105015709368376) (lf 120410953375891) (lf 120410953375891)) (node (lf 2105567) (lf 5369200682) (lf 2105567) (lf 2105567)) (lf 1080976070419546128))))) (node (node (node (node (node (lf 90117) (lf 9298086833846011674640) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 8043681235024925491252) (lf 127005875298439) (lf 127005875298439)) (node (lf 1089990970752647314) (lf 122608834625596) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056383) (lf 972885277557686314) (lf 2056383) (lf 2056383))) (node (node (lf 1812045835) (lf 963875879145439256) (lf 1812045835) (lf 1812045835)) (node (lf 134702591025301) (lf 927853686309896256) (lf 134702591025301) (lf 134702591025301)) (node (lf 1135030266232520860) (lf 6789068426640514777096) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440927) (lf 891820483057057852) (lf 3440927) (lf 3440927))) (node (node (lf 15944596496389) (lf 8855274910680699322396) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564855) (lf 131955220676686) (lf 1564855) (lf 1564855)) (node (lf 68727060930667) (lf 81369229328396) (lf 68727060930667) (lf 68727060930667)) (lf 3277139)) (node (node (lf 85837127663781805736280084) (lf 12885426216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 119310502125705) (lf 122605478952980) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023655) (lf 9002812830075578630164) (lf 2023655) (lf 2023655)) (lf 16107044931))) (node (node (node (lf 1409359877) (lf 900805692213133336) (lf 1409359877) (lf 1409359877)) (node (lf 11745419407) (lf 8855446060660679245876) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 1004421477313478724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050817) (lf 882803388063383602) (lf 17249050817) (lf 17249050817))) (node (node (lf 1140973579) (lf 131955086458904) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651925142) (lf 8855419045659984740416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106389051217826615441096736) (lf 6789203534629336137736) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3277107) (lf 990910671452045372) (lf 3277107) (lf 3277107))) (node (node (lf 1677910035) (lf 9298059818845317169180) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 138554572243056) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 101159096745996) (lf 16175194343) (lf 16175194343)) (lf 3375457)) (node (node (lf 188431) (lf 1008919572671741992) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 105014500868134) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443449529) (lf 882786896194338836) (lf 16443449529) (lf 16443449529)) (lf 85771570872336))) (node (node (node (lf 4765048839) (lf 131948911853592) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 13691699254) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357895706) (lf 118753631862864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 8117540267814424346674) (lf 3211529) (lf 3211529))) (node (node (lf 9346855575561) (lf 837755296490520604) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 119860189937736) (lf 12416639157) (lf 12416639157)) (node (lf 106994141370981130044981282) (lf 828737105475076104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 108858899562566) (lf 3375425) (lf 3375425))) (node (node (lf 48929945329673) (lf 8855401011470265925660) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687948871) (lf 891787499385962504) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852679251) (lf 108857020432396) (lf 7852679251) (lf 7852679251)) (lf 3375473)) (node (node (lf 1826959) (lf 102266258800686) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465358) (lf 6375997482) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250171) (lf 1098959680724369428) (lf 16846250171) (lf 16846250171)) (lf 7600869285471334072336))) (node (node (node (lf 40134926082057) (lf 900819985864507416) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638579221) (lf 13691732026) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057693) (lf 118760074477656) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178773) (lf 882806689282687032) (lf 3178773) (lf 3178773))) (node (node (lf 5570207763) (lf 7379508363183486566428) (lf 5570207763) (lf 5570207763)) (node (lf 33539064504349) (lf 14631403610) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911047) (lf 891787498379329544) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 9003002018643323879512) (lf 3260743) (lf 3260743))) (node (node (lf 12550643867) (lf 864791188308672552) (lf 12550643867) (lf 12550643867)) (node (lf 1646665) (lf 12818284556) (lf 1646665) (lf 1646665)) (node (lf 68727329415221) (lf 828743699055067156) (lf 68727329415221) (lf 68727329415221)) (lf 3539325)) (node (node (lf 15100813457) (lf 138550143057966) (lf 15100813457) (lf 15100813457)) (node (lf 53331750363153) (lf 1004423675128807474) (lf 53331750363153) (lf 53331750363153)) (node (lf 139105000128732) (lf 1098969576329019430) (lf 139105000128732) (lf 139105000128732)) (lf 9298023783451228373008)))) (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (node (lf 126456052375686) (lf 13691682868) (lf 126456052375686) (lf 126456052375686)) (node (lf 103367511432038939215052822) (lf 122609640030268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1958079) (lf 111056043720746) (lf 1958079) (lf 1958079))) (node (node (lf 13624270987) (lf 1135012667535654936) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 1135019269169315904) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 8117233999950018412552) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 107759387836476) (lf 3424553) (lf 3424553))) (node (node (lf 10182836931263069331474) (lf 7600923335263932383260) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 70922862567481) (lf 8855446074954330406990) (lf 70922862567481) (lf 70922862567481)) (node (lf 1639378441600868458) (lf 91264834125836) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3539287)) (node (node (lf 121506840682645) (lf 112163608395816) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564270217) (lf 122605479100436) (lf 14564270217) (lf 14564270217)) (node (lf 16577880247) (lf 828743700665794580) (lf 16577880247) (lf 16577880247)) (lf 864770297587499024))) (node (node (node (lf 4630683653) (lf 1008892084880637976) (lf 4630683653) (lf 4630683653)) (node (lf 1581231) (lf 102266795671606) (lf 1581231) (lf 1581231)) (node (lf 48934106505241) (lf 1098986074036666436) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248952545) (lf 1098976173398392882) (lf 17248952545) (lf 17248952545))) (node (node (lf 5301985295) (lf 1135020364117164056) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558581) (lf 9298239982621621616704) (lf 35737953558581) (lf 35737953558581)) (node (lf 141302345474265) (lf 7748434226463977652232) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359031) (lf 134148204101692) (lf 3359031) (lf 3359031))) (node (node (lf 5838659591) (lf 1008918477186793500) (lf 5838659591) (lf 5838659591)) (node (lf 1459221259681833026) (lf 9298240000213807661152) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040911055) (lf 990893079265738764) (lf 16040911055) (lf 16040911055)) (lf 3490145)) (node (node (lf 1319063) (lf 14630469672) (lf 1319063) (lf 1319063)) (node (lf 8634058124478226456770) (lf 105014501015590) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1153056760913395896) (lf 891794097328144404) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 810727101253877776))) (node (node (node (lf 13355786375) (lf 819754091852234776) (lf 13355786375) (lf 13355786375)) (node (lf 102816485367955) (lf 131953610063926) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733373595) (lf 7248412735) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 882806686598266936) (lf 3326217) (lf 3326217))) (node (node (lf 44531361882121) (lf 10469310492) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 8265105225299742343240) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 909801896486076424) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 111057922818122) (lf 3506497) (lf 3506497))) (node (node (lf 84628054144109948558278664) (lf 9298239962830412316700) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 98531217821732469624815622) (lf 1004421473286946824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7718199347) (lf 120952453726220) (lf 7718199347) (lf 7718199347)) (lf 3539313)) (node (node (lf 2214830097) (lf 8265006131814288850990) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998051014) (lf 134155384815658) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727329366109) (lf 9002812839971183280166) (lf 68727329366109) (lf 68727329366109)) (lf 100065222246416))) (node (node (node (lf 79791760605869319544422404) (lf 1080963973643681816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64324987412501) (lf 123157785346106) (lf 64324987412501) (lf 64324987412501)) (node (lf 1567320846489067548) (lf 134155384815724) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3326229) (lf 9002902921859335503928) (lf 3326229) (lf 3326229))) (node (node (lf 10134659219) (lf 8855247889082935050268) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311925) (lf 981902380201885782) (lf 68723839311925) (lf 68723839311925)) (node (lf 15503777959) (lf 972852292208951304) (lf 15503777959) (lf 15503777959)) (lf 3195211)) (node (node (lf 12550627467) (lf 12214255656) (lf 12550627467) (lf 12550627467)) (node (lf 48933703852103) (lf 122608834625548) (lf 48933703852103) (lf 48933703852103)) (node (lf 13724936101522781798452) (lf 81369229508628) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3539327)) (node (node (lf 352291) (lf 8264961099116549947444) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 105015708975160) (lf 1728595) (lf 1728595)) (node (lf 1056879) (lf 1098976173398310954) (lf 1056879) (lf 1056879)) (lf 8265042144118633463824)))) (node (node (node (node (lf 1138821) (lf 8855446040869469945872) (lf 1138821) (lf 1138821)) (node (lf 162731479343112) (lf 8855364995867386429492) (lf 162731479343112) (lf 162731479343112)) (node (lf 119311441649815) (lf 134153237332028) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658067553) (lf 134148203872298) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944059559941) (lf 981894675969933336) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107957911) (lf 9298086860234290741312) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 747672308961034248) (lf 778319) (lf 778319)) (node (lf 3244331) (lf 972886377069330492) (lf 3244331) (lf 3244331))) (node (node (lf 99516339626131) (lf 8855301932278463594524) (lf 99516339626131) (lf 99516339626131)) (node (lf 11806492703664705568800) (lf 123159664394326) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211051) (lf 118753161723916) (lf 7584211051) (lf 7584211051)) (lf 3359067)) (node (node (lf 120957017759898) (lf 1080973869248479272) (lf 120957017759898) (lf 120957017759898)) (node (lf 12175328513094792527882) (lf 81370236452884) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023669) (lf 882786895388966932) (lf 2023669) (lf 2023669)) (lf 9663873040))) (node (node (node (lf 1220741) (lf 100059182333976) (lf 1220741) (lf 1220741)) (node (lf 1974465) (lf 7600923349557583544374) (lf 1974465) (lf 1974465)) (node (lf 123709622509769) (lf 1004418178912763974) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 9002893911361545863218) (lf 3195139) (lf 3195139))) (node (node (lf 13892722831) (lf 16107044888) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558553) (lf 981896882375311432) (lf 35737953558553) (lf 35737953558553)) (node (lf 9445746397716005191840) (lf 828737102253850632) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3359035) (lf 972885277557784644) (lf 3359035) (lf 3359035))) (node (node (lf 12282159239) (lf 8265069172313467502620) (lf 12282159239) (lf 12282159239)) (node (lf 1459221259480481796) (lf 1004400582565707784) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974385) (lf 5369200652) (lf 1974385) (lf 1974385)) (lf 3309923)) (node (node (lf 1269911) (lf 1080987063388209192) (lf 1269911) (lf 1269911)) (node (lf 121509793849541) (lf 1004421475300212774) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255135803) (lf 972858889278717972) (lf 8255135803) (lf 8255135803)) (lf 112159850037264))) (node (node (node (lf 13355901063) (lf 927840484519739416) (lf 13355901063) (lf 13355901063)) (node (lf 133603213631667) (lf 7379562422871689527354) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407790235) (lf 134148203995216) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260685) (lf 972878680487854136) (lf 3260685) (lf 3260685))) (node (node (lf 10035389081661512728584) (lf 6862972507520915324956) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 138001260109979) (lf 9298167929425630068808) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564549) (lf 990866690986704904) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 1098993765584617552) (lf 3195205) (lf 3195205))) (node (node (lf 84628054252200188107194376) (lf 819754091852234792) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 127008023060679) (lf 1098983321566609416) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443662515) (lf 115455969345548) (lf 16443662515) (lf 16443662515)) (lf 3309941)) (node (node (lf 4362346521) (lf 8265042160611307880494) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092016033906830) (lf 882810542271004722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 114852675792889672658419772) (lf 91264834306086) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 102264245534736))) (node (node (node (lf 110510650499205) (lf 927843783054671896) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325524299797) (lf 9298239979323086733370) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053766861) (lf 74770817318920) (lf 139103053766861) (lf 139103053766861)) (node (lf 3473689) (lf 101162318168120) (lf 3473689) (lf 3473689))) (node (node (lf 12013723795) (lf 918834390011133980) (lf 12013723795) (lf 12013723795)) (node (lf 11658900734477227950108) (lf 1080983771027472474) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16108011720) (lf 972852293551194120) (lf 16108011720) (lf 16108011720)) (lf 3342667)) (node (node (lf 1286173) (lf 864793387331960872) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 118760074313740) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104664576181) (lf 1098959680723828756) (lf 139104664576181) (lf 139104664576181)) (lf 11677319203)) (node (node (lf 1368103) (lf 9297996781644673400884) (lf 1368103) (lf 1368103)) (node (lf 12470404365078690807826) (lf 105015709139000) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105595) (lf 972878680487821354) (lf 2105595) (lf 2105595)) (lf 13691387920)))) (node (node (node (node (lf 1204363) (lf 810733698323546136) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 123157382692916) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 107758515519556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8657838145) (lf 828760191998033970) (lf 8657838145) (lf 8657838145))) (node (node (lf 1206980094371930122) (lf 113263388508184) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 135801968418983) (lf 131954281152576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 74772159741960) (lf 1827023) (lf 1827023)) (node (lf 3440943) (lf 118753162035260) (lf 3440943) (lf 3440943))) (node (node (lf 98966516703378) (lf 7896107269240841109532) (lf 98966516703378) (lf 98966516703378)) (node (lf 581699) (lf 131956025983066) (lf 581699) (lf 581699)) (node (lf 7449927759) (lf 97861903990796) (lf 7449927759) (lf 7449927759)) (lf 3244381)) (node (node (lf 270359) (lf 131955086458920) (lf 270359) (lf 270359)) (node (lf 113813212455051) (lf 1004421474092253204) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105589) (lf 81371108704276) (lf 2105589) (lf 2105589)) (lf 6862891436130552741904))) (node (node (node (lf 1543577607) (lf 13690535960) (lf 1543577607) (lf 1543577607)) (node (lf 32439284441139) (lf 9298023804341949300790) (lf 32439284441139) (lf 32439284441139)) (node (lf 123159866687688) (lf 1099000917913403462) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293443) (lf 972875381953134642) (lf 3293443) (lf 3293443))) (node (node (lf 13892706439) (lf 1135030259721961496) (lf 13892706439) (lf 13892706439)) (node (lf 31339638497305) (lf 8265069196502723313736) (lf 31339638497305) (lf 31339638497305)) (node (lf 876645) (lf 828737103596027912) (lf 876645) (lf 876645)) (node (lf 3506491) (lf 972885278900027460) (lf 3506491) (lf 3506491))) (node (node (lf 13745439023113) (lf 123155772080156) (lf 13745439023113) (lf 13745439023113)) (node (lf 109964384813188) (lf 105012487749640) (lf 109964384813188) (lf 109964384813188)) (node (lf 1657395039200706640) (lf 134148203708428) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3260781)) (node (node (lf 1237135) (lf 6863008546213539004462) (lf 1237135) (lf 1237135)) (node (lf 14765629636) (lf 105015708942378) (lf 14765629636) (lf 14765629636)) (node (lf 16980598971) (lf 8117540251321749930004) (lf 16980598971) (lf 16980598971)) (lf 1080943082922639376))) (node (node (node (lf 13745036271623) (lf 1080962874132037656) (lf 13745036271623) (lf 13745036271623)) (node (lf 1089973376486105234) (lf 8265006138411358617658) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1810525) (lf 1004423677276291154) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 7305793459875714990136) (lf 3440913) (lf 3440913))) (node (node (lf 87970662170760) (lf 7895990175650529263644) (lf 87970662170760) (lf 87970662170760)) (node (lf 137451705688218) (lf 981897982155374670) (lf 137451705688218) (lf 137451705688218)) (node (lf 1958119) (lf 882780299124572168) (lf 1958119) (lf 1958119)) (node (lf 3342661) (lf 120953527566416) (lf 3342661) (lf 3342661))) (node (node (lf 6107127819) (lf 12080021544) (lf 6107127819) (lf 6107127819)) (node (lf 7896134315035445444742) (lf 105014500835340) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846315699) (lf 134148204101644) (lf 16846315699) (lf 16846315699)) (lf 3187075)) (node (node (lf 6510092321) (lf 117659421818926) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192783) (lf 122607492530226) (lf 62128917192783) (lf 62128917192783)) (node (lf 141304224719069) (lf 891803991053746214) (lf 141304224719069) (lf 141304224719069)) (lf 105562780467216))) (node (node (node (lf 109960357789828) (lf 900825483422728216) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443154611) (lf 8043681241621995257920) (lf 16443154611) (lf 16443154611)) (node (lf 123709890863261) (lf 74774038544392) (lf 123709890863261) (lf 123709890863261)) (node (lf 3490077) (lf 9002983986652628320312) (lf 3490077) (lf 3490077))) (node (node (lf 14161436819) (lf 7379535384781250838556) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 1135039061183922288) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 801722100888010764) (lf 7181262891) (lf 7181262891)) (lf 3244369)) (node (node (lf 51129237020685) (lf 1135009369000722472) (lf 51129237020685) (lf 51129237020685)) (node (lf 12101460473106039078920) (lf 134153237331980) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7986798679) (lf 7453286327881157722132) (lf 7986798679) (lf 7986798679)) (lf 15033172003)) (node (node (lf 56628003266567) (lf 9298023803242437673012) (lf 56628003266567) (lf 56628003266567)) (node (lf 133605092909203) (lf 1098983324787834936) (lf 133605092909203) (lf 133605092909203)) (node (lf 2105535) (lf 118753161871402) (lf 2105535) (lf 2105535)) (lf 1135019265948090384))))) (node (node (node (node (node (lf 155653) (lf 117657408552976) (lf 155653) (lf 155653)) (node (lf 100067236438150) (lf 8265042163909842763828) (lf 100067236438150) (lf 100067236438150)) (node (lf 8929206034056095482002) (lf 5369225276) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023663) (lf 107759387836458) (lf 2023663) (lf 2023663))) (node (node (lf 2885787659) (lf 981890277923356696) (lf 2885787659) (lf 2885787659)) (node (lf 16443154581) (lf 13691781184) (lf 16443154581) (lf 16443154581)) (node (lf 9298167940976811278492) (lf 666607515668217864) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3490079) (lf 107757508788284) (lf 3490079) (lf 3490079))) (node (node (lf 29139004497941) (lf 9297996768450533867548) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564847) (lf 138552290541646) (lf 1564847) (lf 1564847)) (node (lf 68727060930661) (lf 972858889278226444) (lf 68727060930661) (lf 68727060930661)) (lf 3293523)) (node (node (lf 85837127663781805736280076) (lf 1008911876090232872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512009) (lf 1004400583371014164) (lf 13490512009) (lf 13490512009)) (node (lf 2023639) (lf 828743699323617300) (lf 2023639) (lf 2023639)) (lf 1008923977362178134))) (node (node (node (lf 4630585349) (lf 927827290380009496) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 9298239976024551850036) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 1004423676336767044) (lf 1777753) (lf 1777753)) (node (lf 2105585) (lf 97861904072754) (lf 2105585) (lf 2105585))) (node (node (lf 1140973575) (lf 13825064984) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651826838) (lf 9298140903429819285568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095537184) (lf 801715504489578504) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3309875) (lf 118754504278076) (lf 3309875) (lf 3309875))) (node (node (lf 1677910023) (lf 13691486236) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 8265123247394833252438) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 882806686598234124) (lf 16175194319) (lf 16175194319)) (lf 3408225)) (node (node (lf 516119) (lf 1080977167783411752) (lf 516119) (lf 516119)) (node (lf 120410416439435) (lf 860285396503117862) (lf 120410416439435) (lf 120410416439435)) (node (lf 2105561) (lf 882786898073387028) (lf 2105561) (lf 2105561)) (lf 8264843985735028801552))) (node (node (node (lf 9597689991) (lf 138546786926616) (lf 9597689991) (lf 9597689991)) (node (lf 102816619602099) (lf 117659958689846) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733439179) (lf 122610042732624) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227913) (lf 972875383295377458) (lf 3227913) (lf 3227913))) (node (node (lf 44531361898509) (lf 864776894657396764) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526455) (lf 123158724870216) (lf 12953526455) (lf 12953526455)) (node (lf 1925351) (lf 9002839845076273135624) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 1098987168514834502) (lf 3408193) (lf 3408193))) (node (node (lf 48932092846101) (lf 8265123215508996046876) (lf 48932092846101) (lf 48932092846101)) (node (lf 56630687883271) (lf 74773166686216) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852679219) (lf 972888576092618764) (lf 7852679219) (lf 7852679219)) (lf 3457393)) (node (node (lf 8191210140627507527822) (lf 7379562416274619760686) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929432590) (lf 122609640030250) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846119099) (lf 91264834158630) (lf 16846119099) (lf 16846119099)) (lf 98965710602256))) (node (node (node (lf 79790579942186610048679940) (lf 927841584031383576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64325255864371) (lf 1008918479200059450) (lf 64325255864371) (lf 64325255864371)) (node (lf 1567320846489067610) (lf 1098997069152944216) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3195157) (lf 9002893914660080746552) (lf 3195157) (lf 3195157))) (node (node (lf 3422740499) (lf 7600869292068403839004) (lf 3422740499) (lf 3422740499)) (node (lf 68723570860085) (lf 15034056800) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 7969885227341442498568) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 1098997064119713880) (lf 3293511) (lf 3293511))) (node (node (lf 14698127515) (lf 900819985864507432) (lf 14698127515) (lf 14698127515)) (node (lf 44535120453701) (lf 14965768204) (lf 44535120453701) (lf 44535120453701)) (node (lf 13724936101522781798452) (lf 81367887331348) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3359103)) (node (node (lf 15101075617) (lf 6863008549512073887796) (lf 15101075617) (lf 15101075617)) (node (lf 62127843385361) (lf 122607492759602) (lf 62127843385361) (lf 62127843385361)) (node (lf 140754468896988) (lf 882803388063301674) (lf 140754468896988) (lf 140754468896988)) (lf 918844284810625040)))) (node (node (node (node (lf 155659) (lf 138548129792016) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 1080976072835465268) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311441748167) (lf 118760074313788) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445859000902036996286) (lf 118753162035242) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13624369291) (lf 112163608395800) (lf 13624369291) (lf 13624369291)) (node (lf 93694038668630720082395158) (lf 113262583201856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 666607518889443336) (lf 794719) (lf 794719)) (node (lf 3457321) (lf 1098986069003108412) (lf 3457321) (lf 3457321))) (node (node (lf 10182836929063844724740) (lf 105563585773596) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11806208975238779568160) (lf 9298167932724164952142) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1639378441399517284) (lf 101158828195852) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178841)) (node (node (lf 87971467575444) (lf 927851479636181032) (lf 87971467575444) (lf 87971467575444)) (node (lf 972888033719779464) (lf 882810540257738772) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781975) (lf 8117396136133673811988) (lf 16577781975) (lf 16577781975)) (lf 900799095143333904))) (node (node (node (lf 10000343173) (lf 1134992876326060056) (lf 10000343173) (lf 10000343173)) (node (lf 1433745) (lf 9297996782744185028662) (lf 1433745) (lf 1433745)) (node (lf 53332287234073) (lf 1099000917779185732) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 882803388868755506) (lf 17248821441) (lf 17248821441))) (node (node (lf 9731956875) (lf 14362001432) (lf 9731956875) (lf 9731956875)) (node (lf 31339772813353) (lf 927853686846767176) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890961569) (lf 7969795155348894924808) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424567) (lf 891820483728162884) (lf 3424567) (lf 3424567))) (node (node (lf 5838921751) (lf 1135019266753396764) (lf 5838921751) (lf 5838921751)) (node (lf 1459205866317692932) (lf 107764958093380) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040911023) (lf 101162317971468) (lf 16040911023) (lf 16040911023)) (lf 3514795)) (node (node (lf 1319055) (lf 15033172008) (lf 1319055) (lf 1319055)) (node (lf 8043708269824413548682) (lf 882810541465698342) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056315) (lf 9002902902068126203924) (lf 2056315) (lf 2056315)) (lf 837748699420753936))) (node (node (node (lf 11208351879) (lf 864790088797028376) (lf 11208351879) (lf 11208351879)) (node (lf 133603213615283) (lf 138550679928886) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003407855819) (lf 12818677840) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178765) (lf 891813885987225656) (lf 3178765) (lf 3178765))) (node (node (lf 10035172900632860393480) (lf 1008892084880736284) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064487979) (lf 9298122893429356281928) (lf 33539064487979) (lf 33539064487979)) (node (lf 133056612319426) (lf 74772159889416) (lf 133056612319426) (lf 133056612319426)) (node (lf 3522881) (lf 1098989367538090058) (lf 3522881) (lf 3522881))) (node (node (lf 84628054252200188107210772) (lf 837765192095219752) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118211393167559) (lf 1004423672310235144) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577896691) (lf 7248412684) (lf 16577896691) (lf 16577896691)) (lf 3178869)) (node (node (lf 4362346525) (lf 8855301942174068244526) (lf 4362346525) (lf 4362346525)) (node (lf 999912930287337614) (lf 1004403883919212594) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329366077) (lf 828753594928267302) (lf 68727329366077) (lf 68727329366077)) (lf 7084387473004291375120))) (node (node (node (lf 79791760605869320014209030) (lf 1135007169977434136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538930286613) (lf 131953878499386) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709890977997) (lf 666607512983797768) (lf 123709890977997) (lf 123709890977997)) (node (lf 3375385) (lf 9002920936257845018680) (lf 3375385) (lf 3375385))) (node (node (lf 10403094675) (lf 9297969746852769595420) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 1008923977966157910) (lf 68723839311901) (lf 68723839311901)) (node (lf 1974503) (lf 74774039101448) (lf 1974503) (lf 1974503)) (lf 3244363)) (node (node (lf 14698111115) (lf 1008906378532012072) (lf 14698111115) (lf 14698111115)) (node (lf 44535120453641) (lf 6375997452) (lf 44535120453641) (lf 44535120453641)) (node (lf 1675407238955302964) (lf 972858889278406676) (lf 1675407238955302964) (lf 1675407238955302964)) (lf 2684641304)) (node (node (lf 417827) (lf 7084387492795500675124) (lf 417827) (lf 417827)) (node (lf 63228026216531) (lf 122607895019576) (lf 63228026216531) (lf 63228026216531)) (node (lf 1007727) (lf 101159096746026) (lf 1007727) (lf 1007727)) (lf 8855337954478412857360)))) (node (node (node (node (lf 1204357) (lf 9298167898639304491024) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 9298086853637220974644) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 134155384815676) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067521) (lf 990910671452045354) (lf 8658067521) (lf 8658067521))) (node (node (lf 9887580933094851559428) (lf 1008916274136809496) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802102669491) (lf 117660629778496) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843423) (lf 828737101985300488) (lf 1843423) (lf 1843423)) (node (lf 3260715) (lf 111056043720764) (lf 3260715) (lf 3260715))) (node (node (lf 99516339626117) (lf 9298023790048298139676) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526433) (lf 131955757547606) (lf 12953526433) (lf 12953526433)) (node (lf 7584211047) (lf 7248101388) (lf 7584211047) (lf 7584211047)) (lf 3391835)) (node (node (lf 120956816408724) (lf 113263388508200) (lf 120956816408724) (lf 120956816408724)) (node (lf 12175328519691862294538) (lf 122605479264276) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577896633) (lf 891794094777925652) (lf 16577896633) (lf 16577896633)) (lf 1008885487810838544))) (node (node (node (lf 13221666949) (lf 102258474024984) (lf 13221666949) (lf 13221666949)) (node (lf 1974417) (lf 105565330604086) (lf 1974417) (lf 1974417)) (node (lf 15101272279) (lf 972886377539240006) (lf 15101272279) (lf 15101272279)) (node (lf 3219847) (lf 891810588123512882) (lf 3219847) (lf 3219847))) (node (node (lf 11745222795) (lf 16912449560) (lf 11745222795) (lf 11745222795)) (node (lf 31339772715033) (lf 1008918480139583560) (lf 31339772715033) (lf 31339772715033)) (node (lf 1153045214564941984) (lf 7231952413996934955016) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391803) (lf 107759387934788) (lf 3391803) (lf 3391803))) (node (node (lf 14429642887) (lf 8855364982673246896156) (lf 14429642887) (lf 14429642887)) (node (lf 112713432342661) (lf 860288693024784392) (lf 112713432342661) (lf 112713432342661)) (node (lf 1657386792662171728) (lf 118753161871372) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3342691)) (node (node (lf 1269903) (lf 1135030259721961512) (lf 1269903) (lf 1269903)) (node (lf 13758972100) (lf 105014501408806) (lf 13758972100) (lf 13758972100)) (node (lf 16980599027) (lf 990873288056635412) (lf 16980599027) (lf 16980599027)) (lf 927820693310341136))) (node (node (node (lf 13356032135) (lf 12080021528) (lf 13356032135) (lf 13356032135)) (node (lf 837769598330101906) (lf 918839889582620730) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9224371956933029675162) (lf 134155384815696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 990893079265771576) (lf 3293453) (lf 3293453))) (node (node (lf 10035389081661512712200) (lf 7084333436405832597532) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 104466155454618) (lf 9298239987019668127816) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892455) (lf 74774038937608) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 990910671452045392) (lf 3227973) (lf 3227973))) (node (node (lf 3959660571) (lf 864790088797028392) (lf 3959660571) (lf 3959660571)) (node (lf 118210990497927) (lf 1099000913752653832) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577880275) (lf 990910671452045324) (lf 16577880275) (lf 16577880275)) (lf 3342709)) (node (node (lf 6509830169) (lf 13691633710) (lf 6509830169) (lf 6509830169)) (node (lf 53331750412361) (lf 1004410480989077554) (lf 53331750412361) (lf 53331750412361)) (node (lf 114852675792889672658288700) (lf 972868784883204134) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7379562399781945344016))) (node (node (node (lf 79174032212100) (lf 12482723864) (lf 79174032212100) (lf 79174032212100)) (node (lf 11363464596172608782356) (lf 918844288031850560) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510733389981) (lf 882780298318807048) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490073) (lf 1098979471933440056) (lf 3490073) (lf 3490073))) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 1135026966556016730) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 9002983960264349253640) (lf 1925227) (lf 1925227)) (lf 3359055)) (node (node (lf 15944730714125) (lf 927843783054671912) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166948361) (lf 122610042732556) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980549813) (lf 6789203541226405904404) (lf 16980549813) (lf 16980549813)) (lf 11677491246)) (node (node (lf 30239724216359) (lf 7379562419573154644020) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470512451469747699730) (lf 972882535221231672) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2105591) (lf 1098979471933243434) (lf 2105591) (lf 2105591)) (lf 963882480107700240)))) (node (node (node (node (lf 873778601320824964) (lf 819740897712504856) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 61026049810471) (lf 131953475846196) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 945863686705791044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105597) (lf 828760193340211250) (lf 2105597) (lf 2105597))) (node (node (lf 1206980094170578948) (lf 1671192) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 135801968320663) (lf 138551351017536) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 972852292208640008) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 120952453726268) (lf 3457327) (lf 3457327))) (node (node (lf 98966046916740) (lf 8043681221830785957916) (lf 98966046916740) (lf 98966046916740)) (node (lf 614467) (lf 138553095848026) (lf 614467) (lf 614467)) (node (lf 7449927727) (lf 972875381952888844) (lf 7449927727) (lf 7449927727)) (lf 3277149)) (node (node (lf 270351) (lf 138552156323880) (lf 270351) (lf 270351)) (node (lf 129207314784459) (lf 1004423673115541524) (lf 129207314784459) (lf 129207314784459)) (node (lf 17248985273) (lf 1098959680723976212) (lf 17248985273) (lf 17248985273)) (lf 7084252365015470014480))) (node (node (node (lf 2617319431) (lf 113254932480024) (lf 2617319431) (lf 2617319431)) (node (lf 92484965266054652776169490) (lf 918844287360761910) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1794139) (lf 111057050402890) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 97863783284786) (lf 3318163) (lf 3318163))) (node (node (lf 13892968591) (lf 1135039055815114776) (lf 13892968591) (lf 13892968591)) (node (lf 35737953443865) (lf 8855365006862502707272) (lf 35737953443865) (lf 35737953443865)) (node (lf 942181) (lf 7748461248061741924360) (lf 942181) (lf 942181)) (node (lf 3178813) (lf 9002983993249698086980) (lf 3178813) (lf 3178813))) (node (node (lf 48929945346069) (lf 131951865233436) (lf 48929945346069) (lf 48929945346069)) (node (lf 112163408068740) (lf 122604673794056) (lf 112163408068740) (lf 112163408068740)) (node (lf 1974511) (lf 107757508788236) (lf 1974511) (lf 1974511)) (lf 3309933)) (node (node (lf 1564823) (lf 100067235512366) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 14965768234) (lf 1695823) (lf 1695823)) (node (lf 16846315739) (lf 972858890620960788) (lf 16846315739) (lf 16846315739)) (lf 1134986279256391696))) (node (node (node (lf 22541666230281) (lf 1135006070465789976) (lf 22541666230281) (lf 22541666230281)) (node (lf 1089973376620322962) (lf 8855301948771138011194) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725987057755) (lf 122609640243282) (lf 68725987057755) (lf 68725987057755)) (node (lf 3457297) (lf 882806687403638840) (lf 3457297) (lf 3457297))) (node (node (lf 1204243) (lf 9297942725255005323292) (lf 1204243) (lf 1204243)) (node (lf 35738222026805) (lf 1008919579919646798) (lf 35738222026805) (lf 35738222026805)) (node (lf 2023655) (lf 7969876220142187741192) (lf 2023655) (lf 2023655)) (node (lf 3162439) (lf 1098999263142838352) (lf 3162439) (lf 3162439))) (node (node (lf 6107389979) (lf 1008905279020367912) (lf 6107389979) (lf 6107389979)) (node (lf 8486430125394151096454) (lf 122606686879756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16309182643) (lf 747678906030800916) (lf 16309182643) (lf 16309182643)) (lf 3219847)) (node (node (lf 10805813393) (lf 119858445107246) (lf 10805813393) (lf 10805813393)) (node (lf 53331750412305) (lf 1004418177570586674) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153060609606975708) (lf 945847186716491814) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 8043645186436697161744))) (node (node (node (lf 109960827576454) (lf 112163071459352) (lf 109960827576454) (lf 109960827576454)) (node (lf 134702322573461) (lf 8265042170506912530496) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103322218653) (lf 1098953083653816328) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522845) (lf 990893080339775544) (lf 3522845) (lf 3522845))) (node (node (lf 7748434236364146507923) (lf 918836589034422300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516143) (lf 117661569302606) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 828743699054886924) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 51131384569877) (lf 900825483422728232) (lf 51131384569877) (lf 51131384569877)) (node (lf 119310502125765) (lf 134155384815628) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798647) (lf 801722102901522452) (lf 7986798647) (lf 7986798647)) (lf 15033172035)) (node (node (lf 56628540137479) (lf 918844287226544180) (lf 56628540137479) (lf 56628540137479)) (node (lf 1089990970954113218) (lf 1099000916973879352) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056439) (lf 120952453562410) (lf 2056439) (lf 2056439)) (lf 113259361976336))))) (node (node (node (node (node (lf 286725) (lf 119856431841296) (lf 286725) (lf 286725)) (node (lf 126456052433063) (lf 8855337974269622157364) (lf 126456052433063) (lf 126456052433063)) (node (lf 48934106587207) (lf 12818448444) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023647) (lf 1098986069003108394) (lf 2023647) (lf 2023647))) (node (node (lf 5033271307) (lf 1008911876090232856) (lf 5033271307) (lf 5033271307)) (node (lf 1098979476296319124) (lf 1008918479602712640) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135028616763637916) (lf 7231790284410349322248) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3162407) (lf 972885277557686332) (lf 3162407) (lf 3162407))) (node (node (lf 83417800140907063963435012) (lf 7379562406379015110684) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1581121) (lf 8265105228598277226574) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 81371108376588) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359063)) (node (node (lf 85837127663781805736230924) (lf 1080969471201902632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14564270277) (lf 1004403881905946644) (lf 14564270277) (lf 14564270277)) (node (lf 2023607) (lf 7231952420594004721684) (lf 2023607) (lf 2023607)) (lf 702640708586242064))) (node (node (node (lf 1409392645) (lf 10469212184) (lf 1409392645) (lf 1409392645)) (node (lf 16040452239) (lf 7084387493895012302902) (lf 16040452239) (lf 16040452239)) (node (lf 53332287348809) (lf 107764958199876) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105569) (lf 972875381952970802) (lf 2105569) (lf 2105569))) (node (node (lf 3154255887) (lf 1008919572671741976) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 8855446067257749012544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095471648) (lf 7231925392399170682888) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326259) (lf 1098997064119550012) (lf 3326259) (lf 3326259))) (node (node (lf 3691192343) (lf 963882480913006620) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 8855446079352376918102) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 101160438923276) (lf 16040943823) (lf 16040943823)) (lf 3440993)) (node (node (lf 86441664369572614215221262) (lf 1135020364117164072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509461643) (lf 1004400584578973734) (lf 129206509461643) (lf 129206509461643)) (node (lf 2105529) (lf 9002893894868871446548) (lf 2105529) (lf 2105529)) (lf 8855139796094808195088))) (node (node (node (lf 10134560903) (lf 11677319192) (lf 10134560903) (lf 10134560903)) (node (lf 100617462112403) (lf 119858981978166) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139091) (lf 120952655151184) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260681) (lf 9002983983354093436978) (lf 3260681) (lf 3260681))) (node (node (lf 44531361898505) (lf 900805692213231644) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953526453) (lf 131954818023496) (lf 12953526453) (lf 12953526453)) (node (lf 1990887) (lf 882780298319200264) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 972886378411655238) (lf 3440961) (lf 3440961))) (node (node (lf 48932092846089) (lf 8855446047466539712540) (lf 48932092846089) (lf 48932092846089)) (node (lf 98530627489893313900199942) (lf 945830694914506760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986896947) (lf 115454224498700) (lf 7986896947) (lf 7986896947)) (lf 3482023)) (node (node (lf 1318945) (lf 105564793733166) (lf 1318945) (lf 1318945)) (node (lf 131405532717255) (lf 118760074313770) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298289549712696230074) (lf 801731997163995174) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 8264952072126085890064))) (node (node (node (lf 79791760533807327459983364) (lf 12214255640) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538661834773) (lf 1135019268766662714) (lf 33538661834773) (lf 33538661834773)) (node (lf 1567305453124927516) (lf 122610311331932) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3277077) (lf 891813886658396216) (lf 3277077) (lf 3277077))) (node (node (lf 3422773267) (lf 98966515908636) (lf 3422773267) (lf 3422773267)) (node (lf 68723570860061) (lf 16107798640) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 891787500258377736) (lf 16577781959) (lf 16577781959)) (lf 3424585)) (node (node (lf 12550627475) (lf 112162400288808) (lf 12550627475) (lf 12550627475)) (node (lf 48933166964805) (lf 107764957872140) (lf 48933166964805) (lf 48933166964805)) (node (lf 1675407238955417652) (lf 882786895388819476) (lf 1675407238955417652) (lf 1675407238955417652)) (lf 3383707)) (node (node (lf 1008911880453062800) (lf 7084369478396991160372) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62128917192721) (lf 1099000916571226162) (lf 62128917192721) (lf 62128917192721)) (node (lf 1056891) (lf 97861903990826) (lf 1056891) (lf 1056891)) (lf 7600959357463881646096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265105194513416765456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 162731479343142) (lf 113261777895476) (lf 162731479343142) (lf 162731479343142)) (node (lf 135804250415315) (lf 122610042732604) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105473) (lf 120952453726250) (lf 2105473) (lf 2105473))) (node (node (lf 111061010333835) (lf 927851479636181016) (lf 111061010333835) (lf 111061010333835)) (node (lf 93696104730989123407757334) (lf 8265069192104676802624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 9002677715489687502856) (lf 778331) (lf 778331)) (node (lf 3506473) (lf 909835981346619452) (lf 3506473) (lf 3506473))) (node (node (lf 10182836931262867980292) (lf 8043645193033766928412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 96718788228421268288241696) (lf 9298239990318203011150) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441600868452) (lf 107756703268876) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3277145)) (node (node (lf 990879889489084564) (lf 13422362664) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 1004410478975811604) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 828743702544842772) (lf 16577781943) (lf 16577781943)) (lf 112159849906192))) (node (node (node (lf 1122437) (lf 95660598951960) (lf 1122437) (lf 1122437)) (node (lf 1974447) (lf 7379562420672666271798) (lf 1974447) (lf 1974447)) (node (lf 12691792317210438467608) (lf 108858027147334) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162371) (lf 7969876243231931924530) (lf 3162371) (lf 3162371))) (node (node (lf 9731956871) (lf 14630469656) (lf 9731956871) (lf 9731956871)) (node (lf 31339772813337) (lf 13691846728) (lf 31339772813337) (lf 31339772813337)) (node (lf 1153045214564942040) (lf 801715507710803976) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277113) (lf 7969885260326791331908) (lf 3277113) (lf 3277113))) (node (node (lf 12282159251) (lf 113260167282716) (lf 12282159251) (lf 12282159251)) (node (lf 11953940559313576148996) (lf 1004384089891045384) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040714415) (lf 1098979471933243404) (lf 16040714415) (lf 16040714415)) (lf 3539297)) (node (node (lf 1564833) (lf 16107044904) (lf 1564833) (lf 1564833)) (node (lf 8634058123378647646346) (lf 1004410480183771174) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389615707) (lf 909808495837659156) (lf 8389615707) (lf 8389615707)) (lf 864770297587630096))) (node (node (node (lf 13355835527) (lf 900818886352863256) (lf 13355835527) (lf 13355835527)) (node (lf 133602810945683) (lf 8265105215404137693238) (lf 133602810945683) (lf 133602810945683)) (node (lf 120410684874907) (lf 7248535632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 909828284765143096) (lf 3195149) (lf 3195149))) (node (node (lf 10035389073414974177288) (lf 1134992876326158364) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 94905178124558541550665754) (lf 8265123239698251857992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 945830694041911304) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 972892974139195472) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252196339615170568) (lf 112161863352360) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 127007486189767) (lf 105012488142856) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846332147) (lf 134148203872268) (lf 16846332147) (lf 16846332147)) (lf 3228021)) (node (node (lf 6509830173) (lf 918844286823890990) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998050958) (lf 105015306321970) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727329235005) (lf 7231952430489609371686) (lf 68727329235005) (lf 68727329235005)) (lf 7379535378184181071888))) (node (node (node (lf 79791760605869320014209028) (lf 864793387331960856) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 64325524332597) (lf 138550948364346) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103322218715) (lf 801715503818178568) (lf 139103322218715) (lf 139103322218715)) (node (lf 3408153) (lf 945857082321141816) (lf 3408153) (lf 3408153))) (node (node (lf 12013707411) (lf 6863008536317934354460) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810909) (lf 1080981572004216918) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892553) (lf 1098953083654373384) (lf 1892553) (lf 1892553)) (lf 3260747)) (node (node (lf 14698373275) (lf 1080963973643681832) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964745) (lf 115461539381260) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980549875) (lf 990873288056324116) (lf 16980549875) (lf 16980549875)) (lf 810733698323603484)) (node (node (lf 1482885) (lf 7379535397975390371892) (lf 1482885) (lf 1482885)) (node (lf 50033618214931) (lf 882810542673657912) (lf 50033618214931) (lf 50033618214931)) (node (lf 974959) (lf 882806686598234154) (lf 974959) (lf 974959)) (lf 9298059812248247402512)))) (node (node (node (node (lf 1138823) (lf 9298239956233342550032) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 117659824472116) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211661586583) (lf 891820484734795844) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657969249) (lf 118754504278058) (lf 8657969249) (lf 8657969249))) (node (node (lf 9887580933094851559428) (lf 1080973869248479256) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107859607) (lf 119859653066816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 74770817564680) (lf 1827035) (lf 1827035)) (node (lf 3309867) (lf 972888576092618812) (lf 3309867) (lf 3309867))) (node (node (lf 810733704834072708) (lf 7600959364060951412764) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1153027620231119008) (lf 138552827412566) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584211023) (lf 97860561813516) (lf 7584211023) (lf 7584211023)) (lf 3490139)) (node (node (lf 120957017759892) (lf 1671208) (lf 120957017759892) (lf 120957017759892)) (node (lf 120410416455883) (lf 1004418175557320724) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023641) (lf 81369229656084) (lf 2023641) (lf 2023641)) (lf 1080943082922508304))) (node (node (node (lf 1613957) (lf 105557411561496) (lf 1613957) (lf 1613957)) (node (lf 131954281660560) (lf 8265006136212335362102) (lf 131954281660560) (lf 131954281660560)) (node (lf 14564384969) (lf 1004421477447696454) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 9002902918560800620594) (lf 3227907) (lf 3227907))) (node (node (lf 13892706443) (lf 1135024762163740696) (lf 13892706443) (lf 13892706443)) (node (lf 35737953542185) (lf 1080976074177642568) (lf 35737953542185) (lf 35737953542185)) (node (lf 1153045214564909216) (lf 7305739390291907379208) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440955) (lf 1098986069003206724) (lf 3440955) (lf 3440955))) (node (node (lf 14429905047) (lf 117658213859356) (lf 14429905047) (lf 14429905047)) (node (lf 112163609419970) (lf 1004403881100640264) (lf 112163609419970) (lf 112163609419970)) (node (lf 13577380161132323242064) (lf 120952453562380) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178861)) (node (node (lf 1564827) (lf 98967723868206) (lf 1564827) (lf 1564827)) (node (lf 14765629642) (lf 1098983323579875366) (lf 14765629642) (lf 14765629642)) (node (lf 16980599019) (lf 81371108868116) (lf 16980599019) (lf 16980599019)) (lf 9664004112))) (node (node (node (lf 7305658333200028598407) (lf 981883680853491736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089973376620331187) (lf 7600923351756606799930) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9224371956933029609626) (lf 972892981051457618) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 101162318004280) (lf 3326221) (lf 3326221))) (node (node (lf 9731956873) (lf 918829991964557340) (lf 9731956873) (lf 9731956873)) (node (lf 137451705688242) (lf 13826097230) (lf 137451705688242) (lf 137451705688242)) (node (lf 7986798631) (lf 1098953083654209544) (lf 7986798631) (lf 7986798631)) (node (lf 3260741) (lf 118754504278096) (lf 3260741) (lf 3260741))) (node (node (lf 6107144219) (lf 900818886352863272) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 105013292728332) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880243) (lf 118754504278028) (lf 16577880243) (lf 16577880243)) (lf 3252619)) (node (node (lf 4362346513) (lf 1135019267961356334) (lf 4362346513) (lf 4362346513)) (node (lf 62127843434569) (lf 1004411580500721714) (lf 62127843434569) (lf 62127843434569)) (node (lf 114852675792889672121417788) (lf 91266713354278) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 918839886764048400))) (node (node (node (lf 900799099506311300) (lf 1008908577555300376) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416622771) (lf 7600959383852160712768) (lf 12416622771) (lf 12416622771)) (node (lf 139103053766813) (lf 74772159496200) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522841) (lf 9002956965054864048184) (lf 3522841) (lf 3522841))) (node (node (lf 12013756563) (lf 9297978754052024352796) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 1080987069562355808) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 1098953083654602760) (lf 7315742795) (lf 7315742795)) (lf 3457359)) (node (node (lf 18143888187405) (lf 12482723880) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852041) (lf 122610311200780) (lf 48933703852041) (lf 48933703852041)) (node (lf 138554908754100) (lf 801722101559345172) (lf 138554908754100) (lf 138554908754100)) (lf 12885426211)) (node (node (lf 56628003282983) (lf 918839889179967540) (lf 56628003282983) (lf 56628003282983)) (node (lf 133605361377491) (lf 1004421476508172344) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105583) (lf 107756703416362) (lf 2105583) (lf 2105583)) (lf 981896878617214992)))) (node (node (node (node (lf 1089541) (lf 837755296490422296) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852366) (lf 138550545711156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 1004418178778546244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050865) (lf 7969822200036403380274) (lf 17249050865) (lf 17249050865))) (node (node (lf 1206980094371930116) (lf 117661435084824) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7010591510958326464662) (lf 8265105220901695832128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555800657) (lf 74774038790152) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162419) (lf 7248412732) (lf 3162419) (lf 3162419))) (node (node (lf 98966516703364) (lf 8265042150715703230492) (lf 98966516703364) (lf 98966516703364)) (node (lf 680003) (lf 131956428636256) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 97863783038988) (lf 7449731119) (lf 7449731119)) (lf 3293533)) (node (node (lf 221207) (lf 13825065000) (lf 221207) (lf 221207)) (node (lf 120410282221707) (lf 122605479493652) (lf 120410282221707) (lf 120410282221707)) (node (lf 2007257) (lf 7305793440084505690132) (lf 2007257) (lf 2007257)) (lf 7379400270195359711248))) (node (node (node (lf 4764803079) (lf 327704) (lf 4764803079) (lf 4764803079)) (node (lf 92487031319406406334308386) (lf 109963377180726) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133398278219) (lf 115455096930384) (lf 51133398278219) (lf 51133398278219)) (node (lf 3350935) (lf 1098976173398556722) (lf 3350935) (lf 3350935))) (node (node (lf 7600842263877932630150) (lf 810733698323644444) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511056563710483300376) (lf 9298086864632337252424) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 876647) (lf 7969822176946659196936) (lf 876647) (lf 876647)) (node (lf 3277117) (lf 1098986069003436100) (lf 3277117) (lf 3277117))) (node (node (lf 48929945346057) (lf 138548935098396) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630279) (lf 882780300131205128) (lf 1630279) (lf 1630279)) (node (lf 2105585) (lf 107759387836428) (lf 2105585) (lf 2105585)) (lf 3342701)) (node (node (lf 1826967) (lf 7084387489496965791790) (lf 1826967) (lf 1826967)) (node (lf 44535523139655) (lf 107764957872170) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315707) (lf 9002983966861419020308) (lf 16846315707) (lf 16846315707)) (lf 95667175669776))) (node (node (node (lf 40133852274697) (lf 837769590141796376) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 9298023806540972556346) (lf 1482805) (lf 1482805)) (node (lf 53332555816989) (lf 1099000918718709842) (lf 53332555816989) (lf 53332555816989)) (node (lf 3490065) (lf 7748515317645549535288) (lf 3490065) (lf 3490065))) (node (node (lf 1543675923) (lf 6862999529118679597084) (lf 1543675923) (lf 1543675923)) (node (lf 35738222026781) (lf 1080977173957705806) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892551) (lf 882780301003620360) (lf 1892551) (lf 1892551)) (node (lf 3211591) (lf 134148204101712) (lf 3211591) (lf 3211591))) (node (node (lf 10537361555) (lf 1135006070465789992) (lf 10537361555) (lf 10537361555)) (node (lf 8486466154191170060422) (lf 122607492284428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224480056519836713138) (lf 747678907372978196) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3391869)) (node (node (lf 12953329821) (lf 123156980039726) (lf 12953329821) (lf 12953329821)) (node (lf 62127843434513) (lf 972882534818578482) (lf 62127843434513) (lf 62127843434513)) (node (lf 140754468946164) (lf 91266713518118) (lf 140754468946164) (lf 140754468946164)) (lf 8265006115321614434320))) (node (node (node (lf 109960827576452) (lf 927847081589604376) (lf 109960827576452) (lf 109960827576452)) (node (lf 12416622741) (lf 8855337980866691924032) (lf 12416622741) (lf 12416622741)) (node (lf 139103053652125) (lf 666607514460258312) (lf 139103053652125) (lf 139103053652125)) (node (lf 3359007) (lf 9003002001051137835064) (lf 3359007) (lf 3359007))) (node (node (lf 1220629) (lf 102265050841116) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 119860592590926) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 81367887151116) (lf 16846250187) (lf 16846250187)) (lf 3195219)) (node (node (lf 51131384569869) (lf 112163071459368) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490512069) (lf 860278798225293332) (lf 13490512069) (lf 13490512069)) (node (lf 7986667575) (lf 7969795161945964691476) (lf 7986667575) (lf 7986667575)) (lf 15033983072)) (node (node (lf 88859811120682653817520134) (lf 7600959377255090946100) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981902380672499858) (lf 107764957872188) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056431) (lf 134148203708458) (lf 2056431) (lf 2056431)) (lf 8265069165716397735952))))))
set_option maxRecDepth 524288 in
private def p26665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe421cac31d0729129624684a48943123425044a3891a128a4b2c1db12c93f861808fe086770c8419d44b7892a12da18bc2ff062d3f4e1908fd29f8b0c047e24fd1864e3f427c5c1d91f153d1e30d8f469f4f13ec7d34f6d8aba3db2790c3191e413d1617c8f448ebb0c6c3ae4f0b86023c2a114c30504510f4e24d83d2866f0c8419b43b1864a0ec21d6c32507590eae19283aa879b126c1e643cb89360f2a1e8c49b07a10a8618182a0854b0c0c15242a786060a9a1fec32707f9402618082d685ab0c0416a4405864e10121ffc32707fd0d7e191835e8847126421144218932108220fc499083d0a7e181829e85470c0c151436186460d821aec32306b90d66191835886b70c8c1ad43af864a0eba201c3270805106e24c841a883b126420e44b3892a12ca22cc49708b1115624b845488af125c22b44b1892a12c2257c495095d12d624a84b49fcf0c8c7f34fcb864e3f2a78ec4991e393c961818f24a00f00d4381500581c209047c0810ea0070534800c7270ce31d643384fff89c2082a340c681034d3ff601583309ff7043c7fccf9d06611a2e3ac868a8d5b1d643564ff79fda15a27fac16303193fce0bc8c7a9fe315a47f7c3311fdb1b643a94feb81c23f72344c6990d113fa633487529fcf015427583609fcb02e405a801c86630c641984965891a186c25248639fca218c41c82b312c9218e15e88629fcb21ec51782b512f9100619384009fc7073416f8155030519f60c186cf0cf93f862dd82d689531234254433b80620cea63cc5230a421332636cfe118f205f40bf8c6c98f3322c0bc8c789fc33214639817b19a53f7e01680749fbb0c64015810d1f3a0cc2200c55d08013f6e0b0818c9fb3187c2ef4fd7893216341a98420880303ec20042d986020b627eac02f009201d219ec3b306793f4e01b833c9fa303c42014fcf803201d27e6c04904153f2e24b849907f93f2627484e50c1909060f682409f8f0c9c07884009f8b16ec16c4fc389f207ac7994f418c3e3d0218bc623062d3f06193840090c7218c158887a8c931c843244fbf854a04cc03d4fbd86460e0426f835c9f7713841034fb9814e088216dc30105b53ede0b181929f6b3ebc7d9452d8a5a14a42664fb383d6021410b44b78c5612da7d8c4f903d602147c382171f5f1bac3264fad992a358c0a18df2822f00cc08b4fab8c221752782c31d09f63c147d34fa980523e927d3c1eb0112085a7d2c4d106653e8e26884f9063207ac0428029042e1a4419946d98e421b627d0c03703e119a639086689f3f14fc29e860c9f3b1b6c335c6c10cd53e6e26284c70b8d3bc62758ef09f330bfc31681e5062d3e5e31185e09f2b0f9c30b8f938a323e463948f8f8e8e1d1429c4f8d8c2a0c3a7c5c48d0c2e0f9c2534f89850a3dd2197c31909a20cba7c3c0851e713e1626785cd0a193e0e2a280e1021a09047c0c69f0cc53dfe7ac861d0c193dce3168f729efb16642d3860c9ef7050c0864f798112085234fc75b0d3d3dde13f8f75806607c27b9c49503ca12da7b8c0b301b53dbe7b78eb509a63b7a7b7c4cf09a23ada7b6c0fb08093dae012832f00ce1b4e32186d29ed310a444e4f4785ee3d1a7b3c025065d3d96191804f017a0d827b1c1eb03da379a7b0c42911690fe61fc8afe9ebf0f9c1ed87f09e930bdc30b8f491e9e3d7636186998ece1a627adc1af0382036a33cc7610cf11d0e29c87430de93d662db85b509993d5e27e85309eab0bfc18b4f53834203427a8c5190a713d3e28c81f504410f3e24d80bd079d3d3624681db1e8e129c7a5c6cb0e571cb43954f4985f60ac47a3c1db06253d162d9815d059d3d0e18085c31e83148430641978aba03ec12c4195832a06a40cb4f3389863ccc2864f3f84d603840874a31857a0ad4518475d89b2010c1a546438eba190a79ec5bb0c193cee2e5850c9e73008406580989e6f18c43684f3589863cce39b875b0e613cc62e5856a9e5f13dc2844f2d89f21422795c32f0a1a3ca636a87398eae1ce2793c5cd0ad53c8e0b981188d233c8c34846398c721d442b54f258b2204dc15146e98dd23c8e3ad86d09e43134c01583329e3f038c0874f1d8b2204dc20f4f1b839e069c252867f0ece1c8a333c7410ccd3c66374875b0c99047e2c9859b0c19046e1c5807c80ff047c00a811a80fb01fc008807c9e2f125425b4f158b2e1694306429789c20a5c287c0510415142e28784bb0a153c4e78681169e2313dc2864f0f86420e1c19d4f0b8b860b5a003c007000a3c2a786c0ed01d607121e7c52f079d179624d852f07a50ce619083388bc7178c2f985e49e1715141204f0989360f3a372c7210dc91d0e3b387428dbb1d6c37446318c621b72381c32106791bae3ad86908d6318d4375463f8c7e1ac236fc6390e05031e05380c70042344400f802103e2097c0118007000a000c6818d4d1a660a1413c84f91a9e346c10a8545059a1a5412186a38c721a8a31ac6350dbd3c1e190833a9e0b0e4c781c63d0d2d3c062868eff8dd21d6c39b4efd8c2214e2378c37f1a8518f631e86f08d0f1d6c34346a18d421a4e3ab86929df7035477cc7290cbb1d1c32e4ef7826204d400e4ef5826604bc00e4ef3814e034a778c05504150c4617b83109ddf154c12c4eed835606cc0c94eeb835a06d40c94ee987c20f5c56e432d86320cb2773c1db061d) (q (ReplayFast.packedGroup 6 0x2af655e89f505c227ba55ec2e505d6294a3f6c61903ae414a3f3c7ed0fce2aec1ef87ea8fcf0f9c1ed87e68fdb1fb455e83dd15a143e61fd84228aaf156c2ab45d78b62175a87bc1b308b10f0e0ec80a9078612a287ac6d3065943ce31385aaa003075402f83e3200143c605680af0039439e31390e6a14b188485250efa0220c4a876c15521d716c416750e98c26117425350e783c212ca872c1e31e2d438e30d90e2a12f07641ee9096a1c707641f184a8825b15fc096828ea1c3118c4d850df9dea007412382a2a1bb118459050db87c20f5449a492187b62482682c17d02fe341286cc137084541a60ea9068a1af07540a840f981f203d40e250d58602058c0e250d382c60b6a868c165073a115a867c05f2121433629780bd07a140d60b080b720691ad635a86c4a047076c81150518b6641427a9c1cb0cbe19ec7a9413d83b2123406986590cba18ec394813d095119fe33f86710291432e02f8150a19304140e48182a17342e40c143c387861bdc39450c784763d12862c0ef04a9430e09b8420a1830e7c0b68456a17b0e5c85e50bf825a15fc39950bd8be617dc85dc457036a3c2285cc67b0d7542de0da8456a16b0264859c6570db542c600786969dd70654775819301b600b40389092a10b0c0484250af805a3de400e50ad805a42ae7bc8074a15319c43638312a06f16e481b50a782de0b62852c4790969428e38a8724a0f3078423d9078a14340447a3509f83a2427602e80d2a1370c440c290998cf61b2a84bc0a901a111f6310847ca12b0e3c1e742518402094400e507b82aa41ea849c15f02c2007283dc2e720f542460938150a11f05940c9508d80c2402a800c4a92002054a845c50d2113195c39f5087832a3e242f150858b7e0b642abc5570c19087e28f821ea10700a404e4077809601da840c5c305b511be2dc846f0bc141fe0aa82df0309411e17690468a3b0b9c28e507d88c6184c253505d85da417283dc5b105a141e631584b4a0ef185483ac31120e7175c838c7410d8941be02f80d2a043076c810506da01e14da835c1d900be10b4834c4a920020542833c62108f2405a832cef90951418e34c8658a0c33bd4152505f81560f1282ec1cd08c6416282dc5c508b115f624484568a3b16c40aa82f908c6184c0e7848d0e461c9435986790e820b441678183030a175c2ea8f31010a13e42a280e10a121cdc375869f09860854120857d0a3a1cc282cc3e72041415e3a680a50c5d407628b901ca0ab029c829c31120220342828c15d0885413e270904d809208227a9cf530309412e2708208a09304a40a850478c2a0c42822c4df0795410e28b83c2a0830184069503f89d60d7a81ec1b501b540ee0ab8461207316bc2215037872e115a81ac39b011d40ce1cb83cea063078423d84b4a05f0e5c816c16f0b8a115a815c34d079940a61a683d10a77181421045358a7617ac29a5027839a409630c8310a023197c365447d88fa4042811c61b0621408630d8311203f3d2c253501d81520f0a80dc6170a2e403c29c50198a2e0d041e2474b8d9a1d2a80bc1e30969405601781f08cdf19e43375013857a0c32807d00f095140460f084b48ceb19d4365500f8e561d22806c51f04413f362708fcca017034c33085389fe31b7c36b4fbf8b5e11027dcc4a50bae1d043924fa59f163e3677c80d29f07078478b4f7b87760ed41cb84829ef3011402381c49df70f9c77d8f8a8e67069c39946618cc21d2a7b5c52507a13d9e2698ff09e9b0d342104f418152034a79fc61308c6129279dc0fb0aba096a798c5d5099e175a78dc48d1e353cae18c8f2a9e0b0c0c7df4ef383da3e0a773c3191ed51dae0118f7a8ed3133c7984767899e3cea3b2c2f71e991d862db8f408ebf0224782433d864a0cf23adc2fd1f710b5e18282d68eb30bdc7c6475786323e923a8c3191ecd1d1e27d8f788e5b00ac79f423d83da08f2189c2f70625087e17e821e842f07ac10b421583d60852390c1d71de5129e24684a686970c6c1a5428f85f60a3a0ffc1e903fd088617e822087270c741c9428d85f60a32121c1ed048508fe0f6823e8e2f0bdc773430f85ee0c3a186c2f706191b3e015832c86570c64195433386320cca1fac31f07e90d1e18d834686930c6c1a443f1863e0fc21f9c31f07e5110e24784428787124c1e146cd8d9e1b3233bc6cf0ced19863678660834f1cb40d3467b8e5a19ea37cc72d0df11b0639687168cbf1cb432f46758e5a19d232bc6c10cad192e360864a8d4f1b04353400f8e42003a38fc7210e3d1c4639087108cab1c8432a47058e421c123a2c7470e891bde3a386f68d3b1d1c34e468d8e8e1a32354c7590d511b9e3ac86e68e831d843af47158ec21c5235ac7610d691cc63b387308c771d9c31d47138ece1c4a383c7670e0d1bd63b386f48d671d9c35946ab8ece1aaa39ac7410ea11c763a0871c8e1f1d0438746bf8e821afa357c7410d5d1c6e3ab871a8df71d5c37d46ed8eae1bb2328c7570ca1130e3ad84c28c5f1d6c31746fd8eb61bf22f8c76b0be11cce3b485f08e631d942f844c38e62130a342c73509851a0e39984c2834f1a140d3467f8d06069a31dc67f034d003e31d800e8c6f18dc00746338c66003a317c62f001d0b3e17c82ce85a30be41684441891e1102205c49108150f0624983c0878b124c1e24391863a) (ReplayFast.packedGroup 6 0x3d3e17e8f4ea1db162487c50d185ce43b2861c47521a1411e0e69046a0fb073c83e503788e640da7d4c3191f511d1e0f587468e2f186c38b4eeb810a13e410a4eaf89a60dd41984ce5888a0eba265c4cb1dee00741aa842099bb07747754b0b8b22430a3ffc4db09ba18323f3c7ff0fcd0d6e029835a9027204c1b9836d1d5d204e672836519b920060d981ab031d1ffe40087ff07b20f9458547ff90021ffc1eb8812a41b13f41d8480187c60f841ea8800a417013c0e252098fd210b43c9520796422b2421688b4a40b0c347ae875aa4070b0c10352018aae096a8ffc49b016607128fec1d3029947ee22f84a48e031c6c38051f98a2e3e3a8fbc527099942f62368397217a12d40d481ad08ae17fc78447658c361d928fac0a907be145c1e251f3811a112c1d751f183ba3dc28f7c1df1ea947b628b918aa3d3055c8f451eb839e060a8f4c1cf030941fe0e6907ea3cf193404c51e58e5e1b347a351e38a8a09028f0c40721f946068c0893aa3bf44345e251dd96062c7c1ee880aa3b7063424151238046448a8ecc5df0905475e00d83b0a3ab050c44851d386c63c1a8e8c2812029473e1408fa08d0f1a1c32051cd972e3db45c24efb83b23bea8e5c2b9239305348e3c675061d47160bf809ca38711848e0c463163146fe36d8657224146f61df91aaa3770ccc8dcd0b301393f0e2e68fc2a36f076c30d83131e9625928dac495093210ea1c1c49909360e0a8d9c3dd0152076483280d2a3630b347d351af8aa603bc13e825aa35b443c859875692d7260c159896aa357010c26c8348a35318dc3769160a34f03bc019811ca34b18e436b515da2ba1b6a8d1c495092e24fc58e845f164146862a9825a91470f6c451519f9162467645283db1165466e24c84971ed9466608691979fd215aa10fc0ab043d0e0e1c19182a32b073c8c9cf91094d46463288644a31f186428b81d707be46367c78312a317185c1f38f911f1541c632886369f1f3e3c3644ad183b6186c2d7845d05d62b4483885d4a313126424b9184822f03bc08b51878aa23f2a8c2c0f107fd45562a280e106621b4436d86d70d3e19ac8aa4f6d864e3db28c1c04b06b5460649f893988ba24e28bfc5c502de0b6a8bec2ed05ce21ba003c4d30e9a1d4c34f86d9000e0cc283ac6150b5e41d289fc4d1227d436e16e826b1e8940fe02a903e9243436c49089169e7b187c79e517b9f02090a81ec1a9207945e63139016a2ef090c3509106a2eb137c1ae517382f2027408791718cce194a382c7050d4945be21c84b6a2db161420d516b81963b7a8b4c0cb013d459e0438098a2cb458c312860ca2c7161421d5161810e3c9e27b83929e3f09cc79381790ea619a478f42918522082a8afc29104b14576335810ca2b70d9c1985159811a0b6a86cc59121b13c0604384f71e020e4a8abc16b05a9455639a82430e5a0b9c2b55153a08e18ec361509b839a426a8a8c14300d5453e0068242a29b13e428646bd8d3e1af28a2c0e1005604347c08240a283199c36b833296f70b9c52c4b798c5e198a5b7c56b0e9e1ce47c24b63a2821cf42864b57a1f62dec5bc9147228a2d6c5b38b5704be2dbc5b18f27229745043a9514386020c0c8a1514984ee43ea8a3c301060609e4862514596f6134c5b34b7b86020c0c5bd91438aa609ec12b51418db23c8289fc3331e52142289ec5430ad144ee4d489ad085220fa793c5431e4d44e611a84f2a26f0c1417f8236a26b13e43b35133810e0e4a358c6b1072544c60088f06a25f4434896c6970caa443a7adc30505fe3d6c11b4f4981563d22895c5511f8144a61668bbe8dcb009419886d300d11a0e37286828d231a441985103888a0ff24a9d10312a5449e01f806aa24b004400c811ca24700fc0a0806aa243021404c511f89f2130a477d11511dd447627d8392a237097c1645119892602ac0d351178022081288ac303060a3eea889c04b00f544460a3806a976f195404e4bb580960d7a5d5c08909f60e525d4c0871e712e96043809c97470b7c1768a6e96ff0e1c19b4b5b86020c0c52fc0fb0aba097219cc38900620ce2516c0351e1d27960868fe90ad123be5168b7f16b6279430183010bf606bc0db8bb5175606345d1817914be23bc5d4828104ee2edc2ef8ba50b9a0b344824a5f97562ed44f28603060217ec17f88f9059a2e9413d8bb70bbe173448a48ef9756279430183010bf623bc15888c3059a0b845d28a5f119d23be5d589e50c060c042fd830311de0b341708ba511ee297e13d85de945b279430183010bf60c0c17f828504fe09e45db8ba9174a2eac5da85df174617341668a2d12f60ac452f49f385be27ca887c08501394436166910789f23eca470c8e111be0b8447650ff89be0d7a87ec54b01d20fd25d6c0f10239279687e8301060643ec5d28bad21fe27945d582cd17452eb687d8ba5175a43f45db8f7516fe441c886854504821a7c3a68568a21b43ec1358ba4975b3e845d684d11769442e1c4833aa1fb0c0c17f82c921f944262a28568a20f0c0418180dd01c209545d2510589e208da87ed0fd05fe2ea4881d10305620ad4426510390620acc4aa510186060bfc16450fda1f62e9418182ff21fe2edc13290fca1ff43ec5d2830305fe3e245bf826321fb0b245d450fb86020c0c12a9053802a07c2568c2eb0eb10be617c85b10e61))) (q (q (ReplayFast.packedGroup 6 0x1408552f789be0e1427951958c2e4652461c2e111854bbe19192ee90d30af41588868a5eb242c52b82e715254bce462898905ce25ca533c45d1355252e170894a9203240453352f18c2e184c555515b89a2456a78fc0271e3d045e13c8116a14f1714853505f8a3e417a757c0251d5d496e313925aa42f16fc90b52378b2248da915c4eb245543b609890eca1871704861508d87ca4232843c47f210d49d693a9242a5df138c26652ed9e520caa8dfd1bf06614bae00a801900f54ba610892df8d161b1a936d26d1e393ba696f8ee907aa2b7a973c4db0a614b963468672a5c70d34585523fa47e2c7a970cfd108ee4a0296fcee915ed4b760a892db8cea0c3238dc4650e361b52227c08d089e05c296cc9c3138e0b7c46c52d782d60b6a96ac00d012d3fbe269802b1fde15b2969c1e31ee14b262ff85f7259113962728206a47f48fc4594a37946e0ad44434a31a5a228c251cca39056a2222518ca3110f94b4615e82b110cd293e0938129149d4b3e4b082df11813f861228fe0a59315d42ef499ba592266a966c97d0eca26424b3c83b12fe0acc4b352cb899e3b02964c99907b62652963cf871f5e3baa962c0b101b51d2e3a59024a587018c0a84897911e225a953d2a7156d1d2e3a592a4a23b022488e52c195ce2b941ed8ad6a57f038c7ee52bd89ca082295dc4e5044a082295cc0251ecd32ae2a1854519554ade0058066a56b15142b552b380163f72958cac715720f6c56251938c2e464a957ca75057a2232956c3c71ead4aae0158f66a527150c2b2508b8aba4a4a760c4f9010a422c04c4a7194e23b0293ac6171f213e3e30c8f8f204d48ee34c821ea453117c5714ec19d8249d28f5c15708be47aa53bd22914fa29dc53f5229a4520f8491d52a98c320c4a953c3db15594a9630c853694ef0f6c53b4df79bee325c1b98df8a547076c30d84a91e96408a950c1431b094a7e2ba85aaa53b0e5c1e6529b8e6a191a94cc1ab0376036a538cec103a60734415490194e20b84176890094e329c416f8948a52f16bc0ab8461088115f60b4857c83ff010c0ff47cd8f361e7417387cc9faf3f5c266491585c60b9448a4187820a061a3cdc2e105da1e6a487c45d121d4a560ed84a8a52703ec2015291998a0da4732526f848a49bc16c5233a4663c5a947c3e715114a362ff85f70bbd49e667592791ce14a2e089818ca48f17fc3029246a51339d46c582731ca14a1e1b28e68911f4a1c4478894a50f0f841eb88a6a50b0b8c5295157848a455a941c619061d299e4888a5b05ce2aa247eca67125a0b8447e4a678e120b7c533528181e20462146c127051949fe17088faa4fb02cc1e64ec183b6073c0ea88209027204c6758eb306d23b0293dc45f158549e60a08db2a4ef099c71052559556244c1738a5c9c3739646c2826b1c35493692a924c920b0b7417482eb120949d644381c91221061e17492672132061a939ca89150e0f6c54146e589a21b92938c1cd05d2499c84c8180a4df06cc151526d826e494c153526b8036046278dc45f02ae3c6a447c3db111d485e1269216825b07d4096526989b613ca933c1cd05d20c3a932c3f70abd498e26384c90a6105360e4830f0d8e1b2c338867b029949860d5841ea1f3055487c46bd8d7a0bca853c24d214d497e15182a10266082292ec3971ead496e21c90e4a4630d3420d414da462053285cd0d105ce055485c51f78a5647da92cc24d05b1472615c81d3020a0ba48e45257883e106c09a835ca4ab0c9c191841aa4a70c9c2ae84cca4a30ca41da524f80a60a9a926cef70841492e23984568def108437b841aa4933f0422c524788b206cc2115071a0e2027205fc01b003202fa922c2451e49429609b82a6a03f07948525019927a041450e470b8c2e407a384c46305da486a37bc131080519de09383410afe102c384870b0dee19dc80c819d02a1407e09390688c67190c31947178c36407c38b52438c2e12a2920c6ad051d48fe2148b14a46b48d4676523d9e1a04e291dc3d7151d41b630b906ca38f074c08282e9238e053a73fc5d10b9a39fa91cc16f02ce100a91bc13705491f263e483d9142548d675a83691d8548ce0d584209d8f397465d83691ccd1d660e682ed0eb11c5638a86c499cf3b1c6798ce706ce337a763cec71d620dbc75d4ec786d20dd4763419b820a05220a9c1270291053e0a9819b029d48c60cf8182a45f1164241514594261f241ee8a22930f0a2c2a291448f6b1eec3da896f87b61ee2421c843130e0acc4b7522d9e760a9a2eec4730bb948ae02a8208a4532a441ea8aa6a44f2a441ee8aa694a304a40938a508827014c209835ea44b190403452238876100c21152218026005c03d5003a00612a290fc341081548760778258a43725947a58716813f08e413a409b884a12a2001c09f0006026a90cc385009645d2369c6d30ea1485e0b182d896f32de4087521583ba0632909c02b0a8a3d9a908c04b06b9483e2a280e1048547e61f291f89e57134479544cb8b12132a902c1d72409471604291c4a2b700a48ad4f1f899e3c7a8b4c02122d14006216900087870f741e150cf83a2433a82ac1d720a941ae1f1906a9de709ac77951fb839e47ea8f4c45f23d13cf61808f3c866700a4199511989a23c4287cc2fd2231437622f90dca0330f5c80c505983b24162809c1d12025) (ReplayFast.packedGroup 6 0x2b2a55dc327082a1dfc20c84af08da124c56b47018bee17d499344198c4e0c9a1e3c4c706ae2ed219dc3270c4e0c9c20a877f095e11b43804327a6ce0cec248848d078e0c9c9b3877f0922123420c4327a6ce10543bf8491091a0c9c55d93670676124424683c695772c4c1fb8bb48833491c58943c7869a2c4a0b4c16900390cee3bf8493091a0f1c55d8419167e0cec583836b06ee2d0a583cc3506da2d2220cc4df091a124c1e38abb09222c1c3bf84190f0b161492b441986ba0044908877f07d63c1c3c28b4706e630821e3c4150efe0f1c193841907ee47dc5da8357202e13341d18500976b47dc1e583d1074606ec2c684cc967f2cfc610836518692cfe1b58371182d2b2e1d184cc901f00dc7834419882a1dfc248848d15964d841cb880f0832137c5da8b3e883312442468acb082a4d841cb8419101f1244246880e8833137c898835e878f1054248848d078e10641cb8aec967f1e14610837316911e161bb8371167d106620a841908b206d485b8f0888331054248848d078e1e142ff9045202d0f1e20a877f248e106430285ff078e43dc20f44198efe491c1ab8323082a405c3bf924724c210641ab848b037a183431284f2a4c31dfc5595247883a106c0dd860507a110569a5841526bd41ce088858524c110562c2841495e741cc18744158efe105420f81ab02212b6e84c830e9567161420f4415a6be1dfc9a584150926123c559834d15fd2ace08881ab00dd1fde1a7852b07a110569a5877f26b6189c7c18415090e12ba20ac48f26b61dfc9a5924726d21fdc3138f17035e1054249848f15b51056193848b0a4a15541e883fd082a0d5c9b547f795661fdc1f28af2a6b74d2c3bf935b26d3189c872535ba696491c3bf8493091e122c9b48f17035e4d6c57f852526dd4d6e247935b15854dbe193855507a23c241fe8357073213329b4c6272695491e3bf81ad022142de2929268964f0f2c1e686050376108a407c3cb24fa149440783e5164d416e1e583cd0bfe42da3fac16f20b51dfe9b7848f091a2c649b78493091a2c043fa93730efe0f2c19193688eff14942ff87f526de4dcc923848d158a1dfc58f91f707ca0fdc572880908b206a47b8833b0769491e249848f091a2c0458c877f069a4da492383f723ed4dce9b7937189221234589536f8926124421a936f15fa42f4570536f886a4d7a9b6c2c71ea94dae7ac860ca6d30f2c784840d06ae06d480b8458a6b7201c1f28b1aa6b31fcc1f28ae6a02f16f42e084cc95d7149478447f58fea10d4246935b15c91fd69ad8491091a2bb421c936926b64d64192848f091612445758ab10746189c2cb84b5202e06bc3fa83e515de149499f85bd0c194da69ad849309222b629adc49109264d6c1cb8afd086a4d6c1cb936789261234580536581660f429add35b26bd4d8e01a8f06a6bf123c2488b10a6b3123c248935926be2c442498491091a11b41cb8b0687e31b7c1f8536189221234576535fa6b21c029aec4df06b14d669ac935b891e123421a8b18a6b310d49ac8493091a11b41cb8b00a4d7004c93544dd89ba16242665359891a2b929abc22d24554d562e5850a88cf1c7423353538c4e12ba9a8c493091e12442468b25069a2c22889c02f22252d1e1ac9211169210345a3534f80320462567c48f091a11d423d8ace9fe3004c03a470189222b821c8c493091e0e421f8c48f0922150c1f84465891e12442a184650e020fc2232c48f091a1192386c48f0922150c386875688cb172c232470d9fe20fc2217c491091a050c21783f30dfa1c321c8c087072101ee017807a87e7123c24880e307e5474e01a91d29faf0c847eb534d8c4e40c29a5c48f091a2c621a3c03f068d09062a58240872b13dc1ca4069804201a29a4c37f076649f29a3c617094d141e2e684cf0a0d28461f383df14211c5e0ed8716a68b15bc8fb53438606161c30653418c324c52275c05509d54cfe27684cca67b18ac29284b5035a0f423d5c7ab00be20c299dc84f00ba1f02275c4eb06b91e2603180610f1116362c68420a673155c12b48c7918e017441145558ab2155430653378b1218342ac84228df722343f2805d13150fa6065875107d21bec36a454f8a9e1534306504183ae0f648205335822604547f2500d815640325fbc2ed23d52fd65fb8bf503894cce0fa875aa663160c2c084cca65f075c15990a9219d19d615e8674a65b18a416391ee8a6f145c1ef8536a01f075c807500b83ae02a430c851707be402a995c587086a04dc91b841f054e0b0c79d53298b0a4c9e1a68f4d03760f42992d1671e324582991c1d700ba403e87780d28ceb017486b86751e8d3d468078f50a197074486553218cea4aa298fc5e906254c762778f5882a701740a953198c2e4c6298dc34d21994c660ec83e7095101be2c2842080db01bc000806ca38f0ae48e353178c4e10e425753158a32029c8465313898a1324201801906b94c46273860ca60f2af49835291a52239aa3e4c7c9261e1f041eb87c2a61f0f941ef89fe8f931f24503530d88f6439a985c2e505d62962984c1d706214c1e54082dd14c14c160eb861923f20c42981d0ef01a101e603c804500960f42980c3df0fd94bfe1af804f1e114bf60d681b5242a4a2c08a90f0a45b04dc5858f1d245648b297dc5750bc54be62768f588223189c78b410b8222)) (q (ReplayFast.packedGroup 6 0xb1c7cc506d8a2e41b2851c4391101426e29283ca8bcb02f42f25091848a0bd2831c5870542138492f50458ab20ff24f9c2ed1039241640e890513e540a61619244a04f18342268bde931b0f6c4c6496385c2175a157c2b9055e258a808c59124d93fee49e8a9b163e1c245914ff98be6157a539c4450905252e22f921a920749544a5890305da29ca4a5c2df12953fc64d283dd13653ede62480fb1e3904c60988ab29f23154420143a7816e0e9a7afc56f09993d4618280b5011a07127a6c131083d3d2e01483309e6705e4001457d8afa12121fdc02f00e90c8e19183530262107c1fd84cc9103188423c84ae90cf219c4404dc7859a453c10b43a7874e3c22634cf251fcd319e0158ffa98cb0f744544c5b87c2490c39386e718b5318e313843521c9318630b83e1085a3d4262dc3e106f1315e7fc810a989316448524c39888a422a61ad12d220d30ae0a39126984f00f461345498a923f9a613c20d2221303627f8449075d2f7e2aa8402978f15445ccc44508052dce05484930d8e1b2c338865f034e05245adc175019923e680880ce91ef0b7c81348e18566424240ec8e1120a245447c41fb903a07ec7d0821a903b30345b98c6311ee319440e8bdf16b6315c78f9147173123de613881d8bf6182440e88dd850a30d240ecb99181a06bc0db8b73031a05e440e8c65181a23bc30185fb06060c1463185df0b9a233c47b81f511b920765cc8c0d16e605e40d781b7031a23bc0de830103820c0c17f828117ea0a2c40e88f1057a4b3a0fdcc6303f631945e38c27a2862f7a612c28b17e92f1e5b98029178e07ec6328c25181a05e47c48b98984b44bc60641fb83f62f1a0fec69f03d2151407084c30c5e07f48f14b5784be07c20fdcb5703f6315a60ec4c908052d5e5b98b5b17be3e8c1668c0c83f72d5c5ef854501d207ec7d48b7283f713e4268831911de07a436886eb09862dcc0428eeb03f600a43174b5789f21344194831911de07a48a38b5b16ae2e6462b8029010a3ea407185430da218bc37584c303f63baa4f2c55704b91d2e1ef874a8447150c07189e4833b088c10440d581664a6481440cf819e067406a48a39142228c44d4c1783660b625f7c61502ae118484d4bbf81524c02221c4a72146110a433c867177d2e7621c8f7290cf2fbc4588c2503ca18a45ce882704621e4c0e5822b108e3e64162883f10ce2ddc0308c1c97df08c43c983e7173a209c0e58c17268e185c5f74c178c522e744138463182e22d2612c2310f260f947b984391121307644884391e2d305e22d845f115e16e42f04c118b7e49625ffc5bb1f2d2f4e1a6927c973b2e745dfc23311652ed62638576973b22745e9845b08f622c45da8b9d116a18443148bbf1f162fbe7c9822b108d2f4e5e482c510ce20fc9968855173a22d40ef822b1f6e211c0c9819510ea07d40af90c505ca08ec08e91171b8d2f2631491ee977f0f9c458903111391d8e3148762976b08c43c94b9da10e22725c6c68b04252dde0fa80a70a321d6c83180d296cf1514166823e96871464596c61726320f9c7c849bf898a132412d925e9377422c86c494d829e237e0e990a8848303a412048d3a47a071204bd0b3012d1cce014832e8a933c74778454783c20442184cb0b245648da17ac5870545091e123829e843b424c0c6421b93762f4c4698b2d11de0c0417a830305fe237c5f7828b16ce26fc5ff8c27177e289c130910d06120c2c10e821b0d2a1a8c11e823f01ce03942a485470e65237e4dd8bd31eee2e3407088df04be0a04615854513762f4c4df8c27177e45dc5b348df9eee2e344dd8bd3060206bc0db89bf17fe06345b3826702f2237a469c94d11a645245e948d3929a2ffc7bb8b8d060206bc0db8305137e234c5b3494d929a26ec5e989bfa2522ffa4ddcb57184e2d0c5ff494d97de0c04181830505fe26ec4df82b112992d1e013817901392d0e180830314be450c8a38c1d18563c7c5c648d3831a05e44694b3f83a6075c3ca4add924a2ba42318ae48687319c5bb8343184a2d1c014832f0db6195c5da8343184a2d1c014832f0daa1ce42688add17910d0e408834318c120461c3880e86873d2c2fc86010bc230447d08b771892319c5e484f9010a07ac60b8c39168e070c24a849903620d0c40885cd18d20a145ce8027167d20465668b2907120f7406d881086870c6c1a1840718b6461c6348b43099e17347994f4b836206e40c98c111f422ddc24d8f4b173a05e44974f4b8bf2181c1428a2d186b09fc2d54b4786c62d1c4078c24984307ac042862e967f2cfc12f91731821305e24c849b06fe4d725f1c0171fe12b760608c49092a126c63383bb1e5a3d7c1ef8adc976b44845e44b4d87ce268a5a4d0b50ea12d1e24d8c4906ca0dcc61c921916992cfe07180e1167d2d0e2a28543167f2f8c8cd8c5a960f4c647a592a8832305940f0847103212b2e0ee819282db11c4873416982da05a22e9cf07002245d220cc4190ba52aee13d82d88feb078c258477f820a286a3b1c2c523dd122e0b787f50802122a2a6c16f0917171416c44198ec61b3418841878572061a20ac585086e3d321abc52b06ae0f421e3c18902310cee2a785510a9a06f420f432795760c9c3bf84191e2e06bc0d681ab082a12bc236833b09161de41e38acb0c0a47dc1fb841e9597405c3068f090b12) (ReplayFast.packedGroup 6 0x2f3430081b905b646ba9ddc261277609a413393bd0b423e245c353bda77a2e829ddc261277609ac5f685a118294ef67bb8bfca77709845f68f77171509869dd8f89277a098c1308b8aa77b097c0f88015277618040dc82db23423e245e8826d17094eee12f93bb04e209bc7ba8b8aa777097c7ba8ba104da30527f5c26b1fd51e1e0658786a77315149c053b7a76e00ac0128b2ea76f2e3c0118b40a76b134c9d9c28b000d4ec624c849b06c14ebe0a2915d80564574367436189be0d8241cc83905760adc43d483990720ae44be51c3838606fc0d881b923854eb627084f2a7572cf41b48c0298af00ac62b4f9d8056043c7ce832ca753101c3ae53a781962d225f2c499092e2f947b68c5ca74715ac2608f84a2fb45f44914acd885210b4566527f97aa30a49ce8bc0a3872fd45a581411735468e2d08b37170e051c5974b378286051459b4f69a7462c0249cc93908b618042fc85e092733da48d18f69092a125c8e189391275470e24a849723853f2e2a085430a8a3f2c5ee51cb83a6472a801cbdd080e2f5a7b4c45b036206e40c94af587be2c02578d27f15c924b67b48ae0925704a4801492992522be45788461125524a657a892d08ba24a293fcae908ba2b8a57ac45f08c62bd2914d229124949be2a18545183e466c5ea452b8c0a17dc295852724374e842d5506b8c2641aa8bed27f120d207e8be881f05c220822f9c2e124350f1616083c524de0a8c2f99246a74b18a492382f495fb10a41ed8afca7470f741ef8b1ea74315c4266539fa4562c2a9cec545099e4e6e2e684f9273315ac3a686eb0d3e371a9cbc2710282088a77fcf3122c23bfc79745dd8b7217729cac5850b55472e09491caa6df055c9b75393872e0eda9c8c6170a714e1e2309386a71f18b4818538d8a3246320c7c47502ca063a905c05324154e2e27784cc831f07740c746b78d6e1ab41465389817600727dfc1a302a11c6628883d08cfb055c1768fbf270e1c640a2867ca70f055c7df87150eb13e961f381d91f4925be1ef896e80030004005810c8d071a0c1a4538599e63aec1b98ed682e333c480b8170a70716e42ef538189a6452c2b44bad806a2eb29a2c27b2623414c8d05151804645427afc4e326210c861908f5ea02f0c8480b44dd864213720b4c32102d10876190821ca1270c8484952fd86424bf298ec32126394be619092f8a6630c84998533586424cd2830c32120c14cfe1909344a3ef0c8499f50f1864247da66ec32119b9437e19090f0a18f0c8486f452d864214b2128c32104a142be19090ae98f30c8463c4f7f86423dfa7acc3211eb13bd61908ef49def0c8477b401d86420072266c32109990b9617290c68ecf13043b3537f872e4dda9bec38109e54dee0139324a5bb074c96e536da6f60ed2991c029065927ce0db89f2a1c718549914c6185da438a4b1c61512c52416183890496cf09a45b34b0783aa318219dc4990675076e0ed8b06a683075c9a0504181524102994c437265142461619090a52b186c94a524b8b72492a978c4d306654a2e314936c967f076c59f4247825e091a839c43520e52e4e30d92f0874f149c1d34327864e2e4a60dc32718352d161938b44988f0c9c6234b6d864e2db2627c327189d30f61938c3c987f0c9c61f4c53864e314a617c327185d310e1938c429fcb0c847f24677885619da0c3c1d3030d245616e891482bf057c945537b877611d41d8537986fe3c1a9bbc0b31e114dd60eb86590cba1a64364875b0bd60c4a9b9c05d019911be310846e97870c9c5e14bd9864e2f627cbc5b91f2d3d768118f5d04414dbe23090c898130c9c604536b82ca11d456544b7886a12da847c029221d41de0e690769e9f077c847468983ea3d3c3448210a6cf14448c653618152403a9afc5171f1d4d6e0e982bd23194d2e0eb92a8a68f11b41d853278c4e12d23a5c1d70e954c8e1709308a54b0af4991521f8a2e0f6c95250e388c23e9a85cc1d100ba0522294c529045142d619092f91f3d3be60e490d108c61aec85c872b028a48f21e2c5fd0bea42d416c434186821bd438383c50bde487a756cef921c5001e2a280070ad1338e0ed83db0a2e463266cca1b07ce1f12409c81319b23ab41b8836719c533c619085bf0b864cfa655ccab1962152c67853019da6152c71f4cd99d5a33641b58cda9d5b0dbc1bb83751d594b3e2e684f9004a3caa4fdc2e713f54a7e6998e9d02f6365a93ed27d05d60ba449f527d943e0bb4473518d8c324632936d03d03194986211843aa4b3134c198525583ea32428a4c61b2291491e0d58f549df33be4390515385ee055c8a952438b0e0a9291ec613094948468c88066a3cb16ec7ec46338c6601aa8b9c1d32551453e08291eaa293479494a500383aa400a836c3db20d93e360ec8f8c8e97145c3a54bef85da2fba121c54b0485451e30a900ea28701745bb512d8b0e16aa894c1cd02ae060a7d3c5af0c2a175235ac6b521a127ce0dc860c8ef3161c150424381d20b3412186a11f4d0c960b182d486430c8419283b50ef124164f98904982f184c78d429f848a0a8414f85fd182d1a4601486911dd5449e26885091e521d4288bc5fd0be616aa888c61d253d43de0e982bd255107fe26c81fea1cf17f42ef50e583b2034286cc43b22c6108a862c129085241a285ac1a91ea942a60ef8316a14b)))) (q (q (q (ReplayFast.packedGroup 6 0x6c47a1428583623c3213ec1b10c1907160d881c484c3073416f8adb1fc5070e99885aa837f06c4905835c8373003400280988363126c3c3832d092e48641c1802904c240540d88b912312125414282791866126461d8bd70a963d9a0d8c787065a125c80a85f9070600a413e8365065e1b5439c81b103722e1413d8b8b179a2e820dcc1b10c021e1c80a849504f22f820d8c60109aa0e0c24b80290bf209f41b2832f0da21a7c3c38261038606fc0d881b904820a247e68607092a3ddc6128bb28c0f0cb446e859f1735135626a87ef2312125462c46019576181c1c18497005217e413e8365065e1b443188787065a405424d92190c024ea43ae8b41231209e48014abb8c0e0e0c24b80290bf209f41b2832f0da21bf437591e109aa23748c491df181523760f68383092e00a42fc827d06ca0cbc36884d1065a0c645c08ba109b2151488f8b828c0f1e1c1fdc049209e08b41fd46018f0e0cb480a8b8104f22e9a2fcc7870bf2181c300849511ba4052534c4bf072518061968b9e8933126c3c3921904fa0e0c1b28371186d12563c3849509320e2c21d44d5865a461c7c48b96892f0cb413e83830f0e09840df860709362d647bb901524322d847c4827916d62df41518b5f06ca134c7e693b316b90cb626a859f070618040158497065a1b4437e80e304c23e7424d87872432405413d8a6902f22d7c5ba91e116d529a63c384d523a2167c30080e30706125c1308c0f275e2fb226ac383005618040718497065a1b6c32b86d109aa0c643c38bcb16fa30840428099007203041fd4601870600ac24b8601065e1b6c32b84d514d22f2c5be8085168e3052534c3830056125c300832f0db6195c8c38bc516e202145a38c0a8c031354635918718b9135630084d517ca0e0c24b8261242524e62608f2a8c030e0c24b8261177913561c1849704c23fbc9c085cd0a8a150c59e4497870609f43c382610932125c24d836306ca0dc48c18c370b3e30ec2698f2127721b5c5eb87351eda44f4619427d84fa311426a827d236a31121a1c0291ecd09f61a1827d080e31041a1838306ce09848c39189233631545ed921317290d0e3c3849b243230c213ecabb07060d9c21287870bf2125424c8607166e22b458981d504fa16ac1618fcd165d09f624c8495162624e41a18601036206e424b85610aea120c58b932d21d2184c2d78a950e4a1d042ea82e114d23fd413e82d8965f0e0c62a8bb109a61d7479b832a9577126424b8b1087072d541c144d587161e1a1c1cbc1185213e45b28c2d07061cdc5a84383978230a427c8b65185a133c0f58b690f0e2aec611838318322cbc93786eb09863bac26a84d9043241345d74a41898e13ca4e9ca4103ea274a55dc49b0f0e486460c8b2f16ca30b49378261178230a40f584f9099e2aec59b82c30ad23f343a68baf170f13642614abb96ca109455d4b6596aa167c5b28b8f16aa308c8c38c1f09361e1c90c8c19080e16845f885a10bf206c47aa8261037e12643038a17152a22b413e82b3054629125b2cb550b3e308c8c38c1f0f0e126424d92191832101c2d08bf1028a22b25aad10b0f0d2d467c28c00916b219c45a82e110e92d2e0658ee69683126424b91cc967b302c8cd8bd0966f098424a84991436285c2148bdc96672b14560842911212cc62698fea8f0f1e1c7ba8b368f0f1e1c5dc85f9092a126430385ab166e09e421d85f903622ee47aa91890c0e1e1c2d58a2d03860d8c27880db046e08645c3826116822d2c59e8b3316a22cc49ce8b54969700940108b68968309845a08b6516963d9c93f4b4b969631525c3cfcb19564c045a5cc6b16fa4b1c5e54b378f0e1fba55dc5f90c0e16aa3c3cbb90c02070c0df8495093206c40dc878716960a1455d859f170e2fb45fa8b3710ce22b445888750aea0b847b04b4b8f0e2ee40e181bf036206e42cf8bf517ba3e248d147878b3e1e1c5ea8bb917ba3e248e1478797aa2ee4142859f23862e6c5a58c0f0362070c0dc818d16ea036c62281790f0d2f5649c8343092a06c40dc849717aa051c7c48bdd0aea476a5eec26110a92f567c48499092a098430081b92346215443388ad11622aec2ba8f6110ea0b8459e4bbd8a864aaa3f7c1b1037206345de479b8faa1e6c3f74bbd92720d0c30085f9092a125c8ec4bb99eee24e41a186010bf212540d881b9092e06342d091d896cb09846008f6718292d061308b411ece2d52597c31906363062130d3bb165e09848c3919b17cd0986597826127762d945f38bdd17a2474459982611eee4eec5c2802301c60c7c12f8fa103e22f5400893b116be2f5c0bc803f177a2ee25b2cb2f04c23ddc12f860103722d9416d90151f4207c49db8011002a4ec48d08c3b1742317c5be8bcb16aa30b418d803f01c605e45decc210c9a423a5b2cb2f182a097c30081b905b64c42597c2611eee126424b8b651eda2cba5b2d3bb17a209cc5c24b2f84be09840f88011276240547bb8fa1276e2cbc1398c0b167a30045b28c0327560c7c07184d3007e0cc43688c2117792cbe12f826103e200449d890151eee3e849db8b8b165e2e3c5c884d306d20cc436a8739173e2f3626985cd229a2e0a130c26104be2f345fe8bed04e63dd45c34bcd84c22f345c381b9038606fc0d8859f17ea097c3008bed202a2cdc43382dd05b621d25e6c2612776) (ReplayFast.packedGroup 6 0x42fe24890be969300945a4507785da41da893c48f22a5275e27c91269383164491648d793ae235c17389c0a5db059c16d52df9bda395c8cdc4f923354b765728ad707ba1fca957d34707693ab61f18eaca09b41341da51c38aa6470a950c15521914a5694a82b9056e210294ac859057a257293fc2bd109d3ef6363868b041d232677a82a28a933be4464405580aa3ef42a4527b9072255a937ca9d05de2432932c36f1cb5486e2aa841ea2cf0acc5244e6781ee0712558c2bd103e2ac247ec8fd12010936126900892d725ac41f4bcda2ce4224797497b89da1894998921a86d70dac72e83671ccd24265e681f091fb23f448448c392f6230a51dca3b11152ac615e8ab110f13a3e747884492f74bcc17682df12f5230e46788c31189493e12582d495e7074c175861515e549265908a6b05c22a62914c5e3270612024e9c9d313212bb6415842b128127ee2158aec93db27ec4f6520b9dee107a38bc71714c345f41768a2f85be29824e2c42d10cd25f64be89c503ea28ba52ad2f91fb1242652a890905ce2a2a900c49d15b9477e47189f505da28228edc0f915752ac616f882c913f2ac4213842d113d2ac6558888ca3b308e486851cda5f20e0a8e1c55101f90eb604683aca37b17346774c3b9876173494851b5a5f23f642cf81fb023d46be089811500390d060948340a347077406d434182a20d0433646b1a532490a1b6c6b106ee0db4749519b89a24bb4284436b86e20dac72d449583e6081c4778494a32f48ac26f924f06bd4626312853d0b322e7a8c3d39f189131660f180da86a70d4c1aa8c58a1c3438446551838366023c77a40978052025c9915165a126234a2e2c5c52491447e23189189477262415a8a3a9f73184c7dc50fd90822614159896ca1ab2b94542892d236d42d614281188273126409c50af83ea4032856d22915c928f64c58a3d139d1ffe3ff858d099942ae09492dca11f0c040e2508d99ae331c64292131949421619085dea09b0ec422583baa04f02340b483b0a007008c9cb46b199920dac668408989f602241df86b1237928f60fa8a3c956310a45584feba55e262a7e5c303099a163c2ab925e9f933aac7458d9b166238a27dac48127061222416c81f10593e7e572876515093dfe44c887b10462fbc44944cb83763c22191c4cb064643b27bec5c30b7e4e2a601c4e116e2300a7bcd0dd16313d7e30285f70b5531166228cc29957137c2c6432d860209f41968caa9ea318240de84209e874e147a18cdf06e233b27a1c37506ee3ad2382c70521f93cf679b8cb506e232ea79bc37506ee3972487c463121d3c56792903e9e2715547e04f0d87363c22767d01911650f261e481c4836306c41af4ec9925a2b922bec57d00393a3e1598970995716fc2664c6b90ce2a542148a9898bf07543c547fd8ffa0f6c4044c5da02e4992539c48914e60ed262dca9b11660acc525458f8b1e162c2664c59a02e05a422b459d89fe09f22cac5950b3a09f262ac55b0b8d2fd65fa8c5519920d946634c5586da0dcc7414c459cc60dcc7394c419eb2303a60fcc1f1833051c60c4c3b9966392c1b48e4c986f394465983731c9530ce64a8df106e637ba618d197021d30b677b835a98532b1493d8918984b16ec6074c2386360c747474c1f990a05146684c198282366260accb32542394a607c575181718742ef4c038416424c77a81c4830f186c0c34c0199b228725fec24b003904e609c81c497eb3a4466683691d092f3600a8bcc97e303bc00e4bed8f261f1408287a297cf3ed48904be5836a06ec07e4be1a342095c5efc12f24852f7677b842297b705a422a4bd7a5920d725eac55f0a592ca60798138959b17442e78ede95431ce49aa49c98d7e194a4a1cef70839236e30485fb0b55220e441842b084e20ac45d82ed110d220e46d888305da22dc5668b289107220c4e48aa1160e2a7a46dc8291282236c583894297a34484610864c979b155c12c4bcb945a0a1a0b8c019002e13b40b84bc587ae0f545954bc187ae24ca229c45317712ef629e9268977313fc1d8445188a227ca5d9c5d10a152ec67678e3b1c1a3a6c1218ec8975f4ba418949a5856207d44d24ba7a02e115a5d0c4f7063a133c2a18f351e5d2e7e1808cf104f92e6e0b4839f011d2e5e66883691d252e5615881f526e92e461f09294971f10b41f191489717437c06d4b85a2fe422a5c1c1d500c6316a4d2c21125be3d1a03cd36500f126364d28b830f6226449b2898c97070f841eb87b926ca268a4d2c99313661eec1ea936513492e0626e924c878b09141e24b7d8c4211e42594b759fca08a25b8c051009a07125b5c3db0f292da601293a696cb097c7d04b61a46e10025afc4d31ff92d7600d811c93a70c1418189d311dd2d660e682b903352d560548517211926864d0845d134d06c60d8920a96a306c48554b4183623d7a59ec1b121692cde0d89338965f06c47a84adb8362409a55dc1b117bd234e0d888d293cb06c478a48dd836227923ffc1b1266d1fbe0d892008aab06c42aa454f8362153a3c3c1b126851d860d88f128ebb06c43ff460d83623e7a303c1b11e7918060d891648aaf06c42ab45f98362435207cc1b101f1152e0d890ae89ab06c4856449b8362421224cc1b11ef1125e0d88760892b06c47e4438383623df21aec1b11efd047e0d8811e865b)) (q (ReplayFast.packedGroup 6 0xaae15682ab12a52eee97f935c96f72af45bd4b89899a13742aa841a90f3398465f8e7913ae37ca416c81f105a222c16f887896f74b7c7254b6184362eec5fc89d7166928ee65d81431b1521b651d886d1d1d13ae0f192c486b713ac1ad4a6192f6189427693310afa16aa0d8c4df036114c613e875d0a61147628e8f3e93cf137c40949bf88a207124d2c3d10176412a273c75d09990d6e91b835906b6139c15240bd8a5e02f2481c58506bd02f605e822891e7420426648d780224d3a2c7c58f0541228640988629107002c8ae4865a4be3eea426c02500cd212e5b08a5e8a1f4674287456d981e17f488845678ada12f42b342af9cd6101c73b42ab855e0aaa156c2ad10ca2134158884a90cb0af415a89e68e1743c49bb460b96e2412a301d04b003226fa2fdc3db10c9143e778850f00dd15f62cd85930af9107681f8f1d1de2106c20e84e90a1d16361ba8367196d15f61ae854f0aed04d618482052456081c09a858c890b137c27940f781ee0b6a079c0f304b511564508796868743c41e541c1a3a20aa41a18305060606dc0d785fb0382182c1808603037a23bc7bb82c9031a303c12f82770b5207ec78b857d16f608d497b806f07a212145088c0711061152242c339043606bc0db818d06c612146098b8924262f3a242c30516f608d42fd81af1e2e29c4180805912024804242457d835e06dc0c68a710602182c0e0830500b22dec11a92f722160f4410d83bb08b612146038c1317122f3c2a2837125551216480890311862e4c109868f0d1a1cac3648d3688ab29844be43ff92762a6416f8a6a868716a41ff80d901ae08d4154805902220d0c910807b0096011c24c806f202a442c52089fb05864ce48268a110e150d0e885802f06860b0c0f8444f9d0a37e474f85bf1a650d0e1c2802f07fe036403882c904fe087413b825f0b52044411680d7046a474415485a70b3213bc5eb8bd5068605a480b827d090a15f427e8489271611541fb844e890b49741da4343843a0d8c0888059115212148568c1d0dee150446b83431d11235e48088c311ae2a144d288f297ab3df48044bb9a4fa49bc4fc492392462a04177890695f32be4562481781c2038c72043ffa21600bc03a80470096046c03780451faa01f48e882a9202a09dc2cc84f1046e433440b8fcf17c60ed41dd83ff16f643341148a8717a922861b188a096f7441403e4a8787760ed42248bb894532a1c5148b7b1539248e17582e912452d065a0835ea54f2aac22e8aa2a0a32a0453e845d14f52e8e5628ac714f24e9c55c4af9a36e29e255ecabd260e282252cd36d254d245648a890514b12a1e5d18a28915f21d482888ae94cb2a1c53282e115f120de2558837090d4ea63eb83df150521867f28528902f016443047cd8f9a203240ac90112060f9c3e64803902e200c40a83df1619200e1ed83e710054e9e1ed8764a74b29ac8288b18a1572b8444e90ab15092bde2c292c90c3a4c7413e444f81f2113c09c4aef95de2bda1d6c1690759467621b8b0a95df10a45778ad987b62b6257ed23f15fa46729b0c43700dd3d862aa938a9a6f0c4c69b84a6962f2c847b08b16a5e7185c3088b2090c3218456b87f307be2b9a5a0cf9b1681476e1a783990999399e0d992f298cb1e441f38c64983b2b7486a4843a1fa210c1ed89689657096c93187ee902f205c59583dd161d03ce0798e66906f405c13e48338852276a155c833055620da157c2bb055d214660e885099cb16741d5470b94862b9c44e8ae51d921c2a5cccce509922e62228c45123b527de15e885490a3214415e89f6a11f03dc079908f04ad0ebe2ce83ae90c31fcc5738a8515ae18649b042ad85760adc156886089fb13f427f8382a73f11b48bc539793f24e1642a82bd12b54e064488a01020a246297ac87f11120f6c443527f8642120a93dc489080211528a2cf5f25e9307615d82b710f9167627e859c9153120c1dd4897983a0ec2447c9ad135e0f9c3db43d5912e223c45483d511713fc6878936487ff11141ff4be789f22f9a508cee91fe11f0e8a28a110f860f6c3e34b6b83ba3fd255ad27b107249fc4fa489f941e286c1ed8a1c8f2f227c55a47918f2e2dac3c853558ce242e23ffc2b70576219a29dc53b0ffd352e74e8d4b02f236d2436c2bd056221b22bec16908ae023c2be4dbb9aaa05e46dd447788ee0652747ce8f14754d1e2c390c693f7131427948a1913e27ec4505343913a10b457252f5870a4d92953ca7307753fc69538ab493034abc1dd4969907a25a415989809d530b844bc4a35906a0b84422496b92d64b4451a82b510cd2f064bb898305c226c24a3c98313620bb446549219242247c5e0894694a70bb45294d3787b64bd2518d24312cf28c44b343439d520d0c69b4b4d95ca1fcc1f38ae6945323fc49f82e11219209e49d89370852209a479ca2905be23ca57ac3e715e925be3ed91b7101124d60d7818c8f4f24d43d383dd128d1ed63da8ff10f6a25bc5a65339a1e20f428dfc029237d4cde2c79060a647422c8c34fcf802a3f3a988c61526c14c063a38f0317554bce0d5818c973f18945cf4b6986e62da25a5c373169530ae1b78c2a925710a4495522d84d24e72893c1cd224d2e0e2168b82a35b02b406d45bf805246b2126c5bf04993cfe0e78f3ea2a70b149d2501d87be40725b9c1d116e5) (ReplayFast.packedGroup 6 0x29ba487d0e1135923f65748a8505c2298a479c891131e01743f448f1936a3aa44c24559a2fe422c80482d50ab248e20b2c1651595234e0658d3090f301744a64837935a45244c1481f921e2a723fdd08b22fe3cea306c0cb1d0917ce3d387a507be24ca2e2d08f04b115368668ef101790b0616081c08a1702f477885e48a132e1452f44b5974e142224dc2e12545116680b8458849714f45cf416f82de153412585c487d30b5446143c98fc6118c3ce426384c609c41328d7684c736741318e2a86bf00ac0128c84855f126c479421b856a23c20dfc5530ef105c61e481bf055e08cc0b8821b0606259a10dc62b043612b4276859f0b2e14f41f484cb045e2e7c21a860d202e20dc0af81ef06be490c7e59061036606ec2ce808e86bf17cc46e859d19ca0ebc14391f3002e02dc469421b896a06c60d58a3082e313b427882af0b3e08cc2cb83c90a7a06fc265822f173e10d43159079076a0eec2568171060623bc10d886310da1fec10683731186301a0b8c53d173e13c4276860d0b3a05c47e5886310da2fd440f88c3057a0ad442f82e711e105c627884ed06be05c40d843e985560c0c3bc9243025e0cea1e4c2af0b2e06fc21a84f10b3e1094119862b0a6614f45cf91b507d23dd40f888fd002a0f2478943e9855e109429e91b50b2e2e7c0df843509e208cc29981ef0792183443c84ed202e097c1578425236a165c5cf843509e2167c315849d0a6641e41da84ff23ee150456083e90232311400c8b410a1521e644e8ae9150a265c5578a6300c60b8485543e98a66275c43c83e90b9a2b221f4ccc31cc639cc69684d307d11f462078ada88ab115465f87d11cc1240e1b28cb68b07160c48148a9930a0bac4da486f9cfe3a042e78e7c8833185420c485f90be0af415a8a2690bf21bc158885e8f5b1ef43d782e10f590cee3128b9f0fdd06fe278833b115208bc119833b0b3e13c451f8533037e0aac4a788ef04362fcc5fc8b3517f613441b9875113a625f436a8aa1236d253e11981bf055614f419d8597173e167c27884ed0c4a14cc13e835d202e3dd40f88015157623f65bd8c45186630dc60984f917ae2ff20dfc2330676167c27884ed0a66132c0df821b0792218c43687fb06e6313462885cd180d1fee59d8b530b9a2d3a2f9c3b512cd0f2610d8bf3166a0dcc5b041bf846625ac0f7853d067608d42cb8b9f09da167c265822f046613c451f87fb037e26646228c37129e29942f9806107c632ea0dfc4ed0c4a165c12f859f09e214cc1dd83b508b616748fb85411582044c0c583c715f231142858413079206fa285cc3b2522142c26786398c721cea3fdc53d067608d42cb8b9f09da167c265822f046613c451f87fb11fa30dc4cc4c1d83b248f2454d23708751fee27686250b2e09f480b835d11511f461b48e688be71f5c3fd87d10ba217ca491c92323bd304e6388d251a1a00945e74bfd9b0e397c78f8e6497af00a489f4bcf89f244fa5d3cf2906612e5e0dd91829583155c2a7828695730ed48ac904d05b52ad613482731ae921e67408df510f239924ebccb31c96395c4eb8dec8f2b072c3ca4a3f884a0aba4bdd2d717fa4022450c22f2455097612e8a5f1e9921e64eb8cc489973d647ec432f8ef20aaa157c1fb035f0abc0d784ed09e20cec117823324563eec409858724be2ad413d90f2855f06bc278833b0c5608cc78b81ab2486218c409887912cd06be0d781fb89e2203a0d7c4ed067618ac117853d1e2e06ac0d782091f7600642c3878705ea43cc5cf855b04f6096a0d7c33b0c563c5c0d5822f09e208d492181af065e26620d7c33b0c563c5c0d59243095e116c0d781ad1f0614f4119822f09e208d4440846d03f63cf445084cb10f20f44157854f023e47dc27f83b4855f2ae45608ac3131e28fc4e887e912322b2453c82af0b5e147c0fa92050b9a41da43cc62b095e11b44508f17035e14f427684f110f22e9c4bd857d21e522863158f17035e06b40d5853d09e2161483988a10b1a16747849312971337b47278dcd1ca202247264a61924a2a1416f8a628b1b32ac26684dd2435132e2aa83fc865f0d8c79e832e88ab16349328cb486b72e5c743433b89e208cc1178235067613b419b835b065e1154265881324560d7c0298a30899708d4278833b04660cdc1ad8feb065d1156184896686b708bc11984f106760cdc276853d0a7e2e24915845512d60c0c2c38fcb06b60a942ce84ca88ab08bc278833b066e2e24915845493331bec530494f933225fc3d9894f1076017c75644559e7a08bc11a84550df60c24530ca3d19210cbe7308cbf1ce20dcc37d41fb83f614f42998e61197e39e473884d1004a0dcc19786d50e72142427a8a609713204c599806f037a2286276853d0a7e22845c44ba789da161443c933092a72bb448f48a180de06f426484ed0a7e161403786f7114216740d98ba6867713c4407833a914316148b686f7088e183243cc35f26ba013c1cc8f08867713c429e853f046608bc27683b5067621e44bd8fcb055521e627f88790f0e228243cc399073a0d649898784867714cc29f853d09e20ed4276895303e2004419d881316c221e42be8bcf0b550cee276835f22ea16141cc85ab067647da4a9c5330a7e13c41da897b07320e741d081ef12a6204c5b088790b3a2f3e2c28b3292a74d7461693131565))) (q (q (ReplayFast.packedGroup 6 0x164c82782a9012e08c44b3811904f60a82142c55122da3b22039c07900e64e2c2ce87a0837b08c44b3415f8542154c26641398b3a14c203cc2350716025c2d285970b52488406c80d700b208c4116904f005e49a4782807912ce04e46318676827308d421d8a1117ba2fcc208411990a225fc41d82b912b1025e29380970716167c2d2811922160ed42ee81388233025c11a838b0b2e27ec910852722162a1c4c08a590876108c0de926913c9025e88583b5012e0a140af81190a4e036409c811109de0cac24183b1a63a302a195d27f0b26166c2ce4139846a04e204bc32b050a11cc236815f0232025c293910b01b2035c11a823103824054017822d076a29cc827839f073a112c4a1933725ce12640e28b29023e0a1a195c285221611241da4285a2160eea0afd015012e149c06c815f1fb6442c01783b51e1a4db208cc09701b20bfc0db81c1202a0634180860905fe4444514830305fe25ac5f540978a4e025c17f81c102323e2446d4119805a442c11a838b25d648844fd936d0231025e11880d901ae0a14293910b046a025c1c5922113f6152a09cd22113f60ec204bc0d9045a413c0e080d7050a25e412f802d0a4e442c0608f8904f20ed4786858f0a96020400b9221011a2e6c1b1813909ba106c7e8854124d605cc4b580971b9e13441958ff71a59373e6e78e5b1cca37bc725831b09b2133c7e14d2d946e34ba04bce63012e34b22a5d04d0a953c3611a89fb074201c400e4979805a07c2293c0d707a2136c2938f0d00e625e479493a103e13ca61c5914492f308c40e048bb8576435a43bc82b11761ad443b48cd936a25e446686b58d6a411a786c0d707a208d49344bdd8b0a2f7233bc235155e2b5c44e8a8514862b9c57082b30ced36ee135920e955b11fc0ca47e5956e1f941ef8aac9a0b17d47fc4a0583ba064c08981151cf9252e4a58d051b75252e6cc8d3502f63a8a471ca0511c627d44a58a029e17077493644e389c64ab2784c1791a7d3bd60378b329cfb437c55046218b7618842ef48fb945240821e6c3cd1cfa0ba447d4ead8b76302a754c08707293a3e27c8b62937726ec7924c2998522be2744c4dd084539fe8b881089cbf397c6d24e7da50a241a73bcf0b0499397e1398ebe96c7133c5b14e4d86ee331a720d0ff1025213601290f5109937d611a8df494c713445314e1b89a646926facf711421093612684cc9aff4a6c0334d5182f611aa62fcb3f18bd221e59f888703a21f7a3cac1c90f29352e7468e2304d6364a443cb3f18be221a6a2c7dd0fbe11743f14d3780ba084c97281509a4b35346db81791d3d347662288c293db38140428d3e86870d341a148b993da489c1f388b89a1b117454b4c5f83b2317a3d0c7a100dd0a8e2c382a2992315c49c542038406431a454c8a912b931460eb90ef0199090e1218d34989b0d841c64c45905a01743e64c07a302127c7bc4a37980e3d2a22bc5ff08ad21a64348a3697cb08a45f28b74987710e487942439a3a344c6a882431a8919f65cb92428ba70df42e943c788c219f2076c0ed078d30de161934688a702342294717860e1c5a5f0c55317c107f613581fc868310ac1a0468386361a0a484d0fb121119f60e9867c96bb0bec85f400789a6001a579c2b915e525f630e90848dcb0dcc37245158a26145426147fd92fa286a12bd1dd04ae1ff23d3c7a716b9299639a85668f4f0d445bd47a1836606ec53245f38f4e17cc1f387a098670b4c0bf817d19f91e863d387a10be50966042910f1f5e085212bc3e71ed103de12c80f704ad2cee59d8d4a85a7361472a817b1a450956077921d05a60952616c47b03290a8e5cb82a2982705140a38c888b17131c2c5925e980f00a48dc4bfd9fd2159a131c2631c352fee7f282368ec300cc3b04bf980ba41a25ebc4390a8d2e9e7b28fe70451254e9d48a8882c3186418992a50d8e068c9aa408f82c2023a48dd28f0fad20a64148953123610a441140bb879e48ac05d4b85a1e23c2259dcb3b253d1c463888430937f0054148d15f098e0a42208c411081e26fa5bdcadb07a12d86935928124152d7600e8adb1e1927b64f687e096a706b478b4b4f9b26050c66349ed93da1f7a5a0cf7d05b12cee0be817f1a052cd600881f095db4cd414a4ad395a63a9c6df82671c8d2b560ef821c930b26146cb8ea104d63892569cad304e609ac7134ad39afe09a46cc4abf822a4592529c1791f3927ce55088d68ab3156446143cd93de27d416f88e281770f341e580bb257926164c28d7d04e638fa4c2c26704d236e214ac1b5035a063208eca6f023a3bd407782a681e70a4c14a80f313e6071248ad17d130a294c16582e722f9207648a881c93db0f6c1f387d8920b2b5456983db157d20a6576842d084e20a240ec90513da20724c9c7b113260f9c4c847bb87c60f843dd48b987be2a3a3c8c791114e0f7c45c4adb816e4e2247dc2dd11f51e861ed87a0958308c41644abb83a2450a4f3c9e709e52a860c5818903892a0662487fb1e3929be0098b5c81b74bf406d4a65811e3bda531c08516910b4e2ad90d281e7071416980f2947f16e48224a31927a0f943d14a2f9362232c177895a944f02f411b49d796ea08da4e9c99f260a1eda4ccc5551f8d26165178a808f3720b4461806300ba1e6a285c50b046d25f650f845d1431253e9858a9d05ba) (ReplayFast.packedGroup 6 0x180256ac58918b92ad62d7845d1f7129a636e8631007e0efc5348348955b412c0b8430186020b5251fc6250b55284611a83ac90df21bc72c8e550b96395a3b0cfa1239e09dc0324301860206a40da81630ec1266e13c91a6930b00a48dd49798056450408749599fd2442212ac16304aa0b524aac80f02e1092e2cb824a9287134c2b545579e12369206bc55701ad24d627c8f351e5924a67398d271ca239d46c58f1f1cdd23e60e490f891b708d497a458b8492162a0dec1bd1335231631482c52259220e2ba8a548757018c0e9861925d20eaa2e3c5750c3a48a2259c4c7098a2df4259846d0b8d082627082090022480c0f8410b82fa042a03bc071070a01da428c071070a01f23cbc375184d1b9616182f480cb01946904693866201a604e86d480cb01940349015196101a603288f90f2e01a4724464f966a412a034cdeb0042448432b873f010a13445a48f2d0a662312032c6931c4234844288cb1125201a41b180651c660a1c6f5879700424484327864300ce051c5168e4680d301a4032c0651c6e34844288cb10042392426883690ea21b544418e2a80d3203c71940658d2634844288cb100ca24a471088db1b9608340348e491c7e032c37287b11c660ddc5e58e4680d3214465886931c42236c6e5820d125234841b18e3f1bd6032c7c3919100d1236e4288cb11a42236c724492990a232c46908e49007e00f471b8dcb11b748ac10c8e3f258e37aa032c235018221446588e491a421a4c710828700ca051c7238a2d1c66134446288db169123161b1836909e6137c71b40658d26030469088511962008471088c51b9600f410680650c8a19448908dea918b1a4c270822d04123eec02882f490a334847248e2b10a24bdc71b910b1c661344014811b1c8e456c36a8883813a37aa08dc071023521462998e491a4238fc6f584f9221638cc2688029096a0d8c1b291131c6d2136441884c8f2f032c71f46938d2632c442888c51f4238cc1ba8796918b3ddc4628e2a91f33e8471948c59b0639246908179118a38cc2688a3711b702146f548c59f4221463498cb104be09fc6c18e2b1a42214471988bf1022231472346538046194a462c1790046050c71f8653819645a4329864f0cce190c95b8106917f0d8c407485184fe360c7158d2102f2392412f86931962134438087978b52391a380c14306ea315a349ce491c563ddc6908d83004e05e46f5910f0cae1b6c39f870109a21a4a380c0710236391c796853325ee442c3808f4b1c651c0671b83670d27442c719409d810a1a4c3288739220e0274173914c8cfb19f417782ed12a919f645f82eb118919de5b88ffe8c3f443416686950d7e0bca304c02b005234222f0c23515cd177647c934a8b8b098c2c7cab524ee36422b6ce67083d152e7b78a368a632b6c8154527991231dc6778f1f19d911de2688a3681a30344872888686432cfc18940fd8bea439a07bc0f700e24054295807c81ef03dc07e84df188103de29881f10022004c00a80f70642137c7ac8c0a81ef148473384770b3e3e4455980f68a4306dc49a40f78b4242a42b78593032a17642ed845b1cce2ab423e827d0a5a412c92180f70a4d0c8630e90e71cce0a5423b8aad0a420c8423e854b07622904911454b8c3a16ac880928d18160ebc2dd931d07a61fbc5088985102627f207ec53103de03f413b847701fa422c733847d181e14ac2b685fd24c103f607e84e1188103f60ca845b1cce0a54290832108fa015c56a90930a9615d494682870b52303c037852b147e03f45bd88131745152e1548575050d14c6190847d1f1200cc7ba8f77022642a42f1818b251a14c49d684f31482137c970856d08762f749108b8b13ad14c67ba852ba63a303a290d0871fa5139e2ed85d90a9e139a190c4f1064111fe117904a819b075c06643218c3e2954290847f066e16841904521a5f217821d6c4f100f90c861d6928d0a42148c19043ad846a13c497c84ed00fa302c0b885930759149e19790d489ab017c3d94499a21e42248a6441b834203140c240f3995e32942e68cb081af03cc2e24097812e035a0c6c1b303be06340d981df05fe08c426a4411885a2e421d6c1f311de0d7209ec61320d604f480041a58a8a0384618413d8346067c0d2813c87570af418943a9886e03621b5c1290856432a195cfbb056a4952142c12908564b0a10ec4351ee50366162830881af10cc1a6870116a60f4204bc34d0bee1814219923280f734fc1ba8c7a80f32a1c1da8f5704f901ce9a18aae80e301c411a92f680e3025c06c8079022201ec88580d7046a030480a8231038204640388e791ce234a47308df309a23ba48df407184620704017809701b201e4088807b221608d41b58071244227ec5c0879680e3035c03c8097202a08c40e0811901b200bc088807100e608742648ec922da1e841fb83aa843b445c7af88db271614041d681c51d923d7c88b85010b0a3bdc1d486f680e7025c06c80790222164c2cd82851d923d4403941198a560f4203dc32b012e01e406c811100f6046476441bd846a228c15e927282330aa458593950c52259a03dc09700f6161c0de407b845a413c15480790656025c2d5862912ce046406c809700f2490c02382a1049216ac30e8f5f26ca044411a802f00f609e4830867d271608741d4848912524b0476a432b845a)) (q (ReplayFast.packedGroup 6 0x203c0464057811a203c37f808d03f616a40db81b5036606a401b827704be0aa481e8a8b058e16642d3806f0a562bec44390cd00ae07cc112838308a2114c0b48a53a27631ac529923e82d3095c5d84057836a06cc02b8529212605a48138483076d2a2e2d4811094a73ef495441fb83f60232480ccd1195a33d4679939d1939112e45f808c85b30d8c416879b12022a2c2168cea811b1bfc1608277050209fc04682d90895204e011802b18e9131e1ce84c709990b6615482c70b520b64409888309e20eec22d8a5308f62f1457c4a538a66097c48a8bcb14a63a1c8cd8ea485b333c416c4bcb84be24548ea908c978b399c77a4ba39752423495581431d0d112e37f85a9178a112c9b2838d216d112e2d482c708961bfc15483bb10260e3422d8ba2978b0b1c0f78afb226e16a416186ff071a153493493ad0706275c00d8a86977708a411b4a539bd2380c6898dfb01c2294a3d2c1d103aa1e925d4c06519ae3a3475380e1028645725cdc4cf09a63a2a259cd590b9a355a225c08d0dfe09dc2d4838d05aa4eb493484f30b524da42d3913715f60e0c11481ad09650236225808d07692da64438983152a1f6c63581291a6d29a645988a510ce338c458444b836a1bfc22584c9209a0f4485b85a90719112e0db83bb076a112c0da9339241a2a1c1c14a659a7a05e474249c98b9a133c9d140899baa3a6c74b8dfb01123a4a2b5c56b09822d8a463c179004e03842a282cd22f6043a3d4c17913091e7e26889848dff0b1c0e0407580e201d231ccca919b633bc6668c9b059a1cb47c08dba8c6b386c92c450d918e1e7a179c5cf02fe47144e482f2897302145b48db6858316a4160828104fe182413b825f1b7a36042a284b90c6a36942868afd191918d625c880e8a1b0dd495c44b986c60a0413f8609058209dc6c085451b3616a412f82c70a56070464692b91b4a0dfc6db8dab09723f4c1d98d071b5e0084065808714d2479a25ccdb71b7a37049a985cf093e2c821a5d1e1080e1bfc37e86350e9a0d2c25c910885830a0413f86090132097c16085cd0a1a18e42b5c4cf0ad63fb47d4463984fe18e204cc27f013218e612f82810c120b0413b8cfb273a33e204cc099102209fc1408609058209dc12f8bc481330a0413f8609058209dc12f809922162f1204cc28104fe1824160827704be0264640939d18fd0266140827f0c120b0413b825f0c722f1412f828104fe1824160939d1fa60264140827f05820ecc6b68d6b1ade032c3d4463980420a0413f86090582173426782771afa032c7608d608a1b0a0413f860905821734267825f09821434532873a81330a0413f8609058217342678277173618e426085450a1a33ec6bd8d790e7a021c78080290caa1b6404c833107b235f231cc27f05021824160827704be18e45dd8d7a8c732ea413f82810c120b042e684cf04be18e488c4ba984fe0a0430482c10b9a2e6c2678d011b42368c7808f11077e1cf46cf8655175221446434bc59af24e746b34b9b850209fc30482c10b9a133c12f8b9b22164e745e284f718fe33e4286873d0caa2ea46b54bc584be0a0413f860905822e6c5ddd39d1ad12e6e13f8277058233ec6bd82810c12133c2e684f70a1a1cf432a80872216320479c8d7c97331bac34f85451b8d0b065cc8afd050209fc30484cf1736364c67f802906c60cc43688b99058209dc6bb854503da3f344288d5d1b2a2e1c27c8d649737442c5ccc27f1732364c67f8d6509f23214140860904ee35dc2a281ed099e2e6c3758eeb043208246ae8b871b2a0dfc4074b8786362e1a5cdc64d1f0e365a5ccc27f19fe359464282810c1202142678b691b2d1a6e920869a844314641104b918586490a5a9c03f16a500ee04284d116d20c6427c817702ea008479584b50ea22d2430886d101861bac77585190a721d240d380df007630825c5c703002600545cc4349807e0dbc1a445db81c215148cc44818bb61224240861d2705176e24485db0bb2458c13e4451836e1142191c4c906451e5e012879681ab01c406a419d809a06720b3c167249d221e4438795893a317a0e7c1cf0f292e0603891a296fb01c48d64afd80e201f252cc98114b12b5624e8afc902b172440a46038c063eea3e8c7d11e2512d626884b488a306a42284ab1860e2ac229dcf510a75131e2638ad496f7137c5dd416fa14e05ba287c4370a1d2c3e26892b31dcd2c3623a8f4e946711e42f1430985860c224c4c1c9039607343c5495f87b628ca467c67d1312257c17488ce85a730cc1698d2b02f23632482c905178a2c3c1f08b0c96b3074c17492db16b11986069866127212bee163823681a3076483280d094fb29f41f38a7e95171f3448083e312292a2654486190c2a2bea544ca890c222a2a3ddc7bb13252dc62e584988ec3009c19886db0cd61d8451b4b35804e2d1c0bc8761801a0422304cdc30ec2369c6dc84d1166a182464787510db6195c6848f871ae51d863048c8f101e0dfc6d6803f070e36fc6dc83630ec236440a38d091ae600840658949a4223e1a3b0cd091b8636e43b08d728f53116c24f85d102fe178c0ca87a90fea25225a9c0870042032c53492248ec318246478fb10ec20b346ce4b3f8a823f0259ac373191e18268858da71b8613446dc802f00ee36b41b28d090c1236743498d7295b710d403746018a4a) (ReplayFast.packedGroup 6 0x1b61408039078e3a340d283750b523a9a01cc03904be03cc1bb83c71736105c13b834b1d0900e612f82c101e606941bb83c71736105c13b85450046038403685a91d0e401408781430cca190c306803880db0f1c12f82c101e60ddc5cd841704ee01b45324039851200e2036c25f058203cc0d28377078e2e6c20b827705b2008c07080cb021a3bcc33282890c8600e6036806703f200e47ff8dd085b30f1c12f82c101e606941bb8b9b082e09dc0a182d8882f0f1c0d280f30582097c20b444b9d16050c1ba8fc8882f3a2c2a28e9f06e64aaa1bbc05706ee112c7e981a501e60b047428b3106ea105a225c1a50582050c20bc5a91d350dde0d280f300ae0b0412f8417028634d41bb8b7f1a61105e20b8fd31a61105e1b98b3086ef0dcc909434b834a015c1b18377066e0b662d48e8684ef0b647d441a58dfe015c0d2833704ee331c1408cd70582097c0798b9b05b23c8213bc6ff05020b0402b80f3034a09dc1a5833719c2328420b802b225e31f220bc34b02f231f21a5c33704be15142e6834b2296250a1a5c54501c23264166917718e909de37f8c9f05021bfc67b82c100ae069419b8cdf09a603cc66a825f059a36ec34f874d2211069607980570dfe0b041408363034a33dc66a8c9f059a36ec35286d916be3f4c66f41a580ae3f4c14086ff034a0d8c13b827f04be42320d2c36301e6015c37f82c104be0d2c2a284cf0b9a105c7e981a518e9105e015863483f70b340fd434b858203cc07080570dfe0a0412f8c7d02f23f4c67084d112f106960138179034903ce02b86ff058209dc140825f08a20d2c079841706c63f4c0328ca7005624e431a44178dfe09dc1a58281194a114403280570582097c19b844b194d0d2e02b827706960d8c19b841706e60ddc2d48e2e882f09dc1a5805706c60cdc20b85a91c75105e1ba8e2c8697015c7e9834b0582008c228827705020194711841702f234621a5c27705020194160845104be0d2c2d482770582114412f8e2702862c3c68b80cb1c49114613b84510b523912228c27700ae11447e98e3088a309dc140806509a60b0437f8277195e097c0b48700889717342b58c6e882f17342678d19093237921a5c4cf06950f1e01b80570e050d2e7fe86d70e6a1b5439c89c885b31b5c39a910884870ecc6654209899e173495a41fb8d7a36ea0e3c4f7010e3e148448b46836f3a847c38dfe82d338a40bc8d1e80af06dc0b48057038e166416385a90dfe09dc140827f0552090c1dd845b110608240fd83b48413189411a90b7173e0ed41cc820920f228a2104c2091cce14842c688b524922da48db842d1665090e0e3880e84130b6448a41b7838e203c02b84df038e05a429985a90dfe0b0413b828104fe097c0db83b503f60e642668541041237dc7a184f9227e3a147268e8684132e8c44841fb89be45d49ae801700321e142638896838f13c40b441b7804e204a046cebd1a820234670416980ae137c2d486ff058209dc140827f04be13cc16382c30a560d8c1bf8ef102d20304785903d036e2d0451441b7975242345cd8023036e3a1c7118dd1169e442401e8d7e836f008c7b3884d0a8a050c713416980ae137c1618ef109e60dfc1b1852b0b4e166416385a90dfe0b0413b828104fe097c1548e7702d22bec182854d07760ed40f7845b09fa13340fd85ff0abe296400b8c4d082e2cbc0e381b702e63e0c31c8a69089e050c09d8bc11a6e25ba0dbca291a663024846844f1d0a3a7c602803b1bf105a62d382c30b5205a47c18afb0a9a095a0b4c0570b5205a408881ad04ee137c73b82c31de213cc1bf83630a560b1c2d486ff05820a0413f825f15f62eec29492ef0a8228a45d4908d17464ae4469879282d309dc02b84df1cee0b0c279837f06c614ac16385a90dfe0b04140827f04be0aa47ad8afb076a13f42a684cd1006150440a8ba314d102360a1865280af023440784f1036e14ac02b4089896634d202bc08d036e16a402b844b006e1bfc1608277050209fc12f82a91eb60b5422983b3058e0b0c2cc84ef0f42082457d850b011207cc11286771ffe0e0c0e38039202e41140b4824308f6294a121ca290486050c66b8ca519920d2c6674243907e083c34686c9061a219a0b4c90102d2205c5d88243004630b406587cd18462f446fd4089806e0ecc3d0808908f60a544438229115e14441e382571c763b5c76c939d1c190f1e4438c6b247e095c8c64089876602244a58989145222bc088846d035a08a42ff852d0abe0fac1e38a8d160a4e1c57f43c7878e1f6c54d886707be11421e3c3c7231e02a44598b1b14a2449c59143c78f2620341e38806929724f43d1890d231e24ba044c9011a3a0222104c08d006e114c1d985a90f4206dc163827700ae0b5422582c104fe0aa49b49215269208b45388209145222be044913b18d648fc9418a690d8e050c5c64453858e06dc1db838f04fe065413b805705aa1bfc7ad85a905820a0412f82a90b32169c277931714e2114c116929900de2a2c4a58a2918d648fc94188270d9631b459d86c10286301c457494b832a24044a5802323023a8c7708d551c8644bc70a4a8ba02e0e5c09c4453836e4c5c13f819504ee015c16a85a90dfe0b04140825f05522bec86684531202252c2f98e9b188a20da229ca2904ae29a4228c143199907ee7b08be4836f))))) (q (q (q (ReplayFast.packedGroup 6 0x2662348c095157d19de04a89f28ccf02545504665812a1f422c6c0950b1915f604a857c875f02541d74663812a2bda27ec09509f9194e04a8b2a8b3b02542ce4643812a339231cc095239918d604a8c028b2b02542ca460d812a2d42305c0951679176e04a8b368ae702544f2456b812a23722abc0950fdd155604a85548a9f02542a74521812a47fa288c0950eb903e604a80f8892f025424b4383812a0e0a1aec09506b9047e04a811e84fb025413e41c5812a0712283cb33116210ac58944c783e23e840088aac89732c6c5918a9b17de24f2259d18121ba470458e445381fe0b02228c09524c61552225c2e30131105e0e8906e8813264c3dd87b907ca26ca202c1d311c10f1e91592bd26c904e604a85a5027106f611a81bc875b304c93c420389d2080a1bbc86d05ce217c461437584ce09a4304433b812a14f419d436f8ac20b020e6c1cd10f90d6e2b984cc86970f941eb87f0863f22740828a0a860b04a430d842923910c0e8ed8b8485ff09cc2e6856a85b300e40f842c180720a1a148c35b05220dbc1b38cc685233a0c1ba8cc884ff149486689a48133366c13f8d9301323614148836322160e1c1bf8c8519fe365c60c8d951aca032c010803f12910a4613f880f1b25026604c8fa084ff365c1488c8504fe0dc408d8d9884ff366c1488c8504fe413c10c8d6519fe0a4e268869084ff0a446428d9b09a20c646ae885119fe36540148d65008613e41498331096a1b4436d86311842195c8d5827f03710a4e1488c8510a236541b28d9685230a446cd84d119fe1d4436d86571b2e3e1c6b2429186e6365a140c4df06fe13ca13fc3df1b2d04ae82386c50e821b2c360867b0d8618540e682f7091e41d42d7912920764a5c6308f31004e0c740438f2f0a86038c5e687370dba1bf48b083f50152449c204812b0e6218bc28f877284ef14945bd909a84cb00d41dd420980e24a620fdc1d12642432a0fccfa1076905a646f91fc812b05a44078094834b0c7404391a882d305a42788f5a82d30e2404a410f87662e2a084c4c1047d025608488ef03e6043404a8f5a821b08d41d6817082130c0c17f810780720b22079c0e1020d025618282ff00e208da044d1150c1501ee270886480db09948844049809201c47ef400d80723e82004c5a1001200e47d08f771d16397c75f8d3f00da00340f8801f002a004480a8e0513da01ec4638e3080f738140f58e8b1cbe337c1488dd9007a1fec75c800b863e038c5bc4009801a00e480a800918f6327c04285a119ee134c4c240098b52002c01c806d001a07c400f807b0b423b948b5800880f701b4269800b001a01ec70b8085130901ee269814306ea1d82005c06d001a355c69c85a11ab6134c13987008013050c1ba807b00ce00240058e7f012901ee32386450cce194496a810880db00e47bb8d071f4200340f8801f002a405403d86091ae202146cd806d097602247d98bb70d2d022616582cd2342360203dc039202a3ddc7d08da509a635c4036cd07191a12e46d2400d80723ddc80a800d191a341c03680cb1b6d01b67bb800d1ae23ddc00680391a0e3e846d29015191a16a46de8375010a2d2426985a10c1100362d4800c80af1bec03080630f1d003601c81f1003e3e847bb901500ae003411c806d0ac201ec225808880f709ac0bc855700f609da044cff319a90036006806d8b423aac0bc8d5a801b015c01c81f1002a00447d08f77202a01b40bc855704e605a463d807b1d5e134c14881430da23f7495f86eb001a354c0cb8f3b0aba0a4c1658d1522fe085c20284f519564042036c057007207c400a80111f4240540b48cd51d1634e45cd82910286375c01e8b4b1d3d015e6ab81791d4900e612f82810582015c07980e1034a00e4036810f03f605e41738dbb0d4a19a43b5810d16fe0222086c03903f604340fc827f0aad07ee08681f900da0b040d2802301e6038412f8209078e3ac42d48ebb02861dac77986650512190c7788d3f1bb200f40fd8eb50196019a104c0571fa6069401f831b021a07e4160802301e603840f68d3f13da18bc3268eb501960252087c0571fa604340fc806d00720b04079827f04be155c08741fb80ae0d8c19b81f90dfe16a47a1410f83f63812086c1f900da00e416081a5004603cc37f825f0652134c13b8209046a04342ed805f00c61eda086c6ff03f20ca412f82c101e60694011803900da09dc104823501c2043c35286690e5a0434176805f00c608cc3d7410f807201b412f82c101e6069401184d301c236ec1738959021d09de269915484130d8c27984df0b52339a0fcc06d058208243a986d9078e3c840798039058201b410487530caa097c9ce81a51a1e07e4700420984be03cc01c820900d9023627c8b99011906de2e681fa811b1cdc283406d8b52015c140806d011a3f4c75e408d836e01b401c82c1034a008c07980570502097c0a1808d06c60cdc0708d4102f2041c33186eb221a381a046c06d05020f1c01c86ff0582097c75b8d4102f202320fcc17922d106de036805705023f4c75f406d8582069407980e10502097c0368ee502860dd48ae406d834a0a04036837506e63b62036c4d1034a0b0407980e104be01b40a18fdc80db0a0416080f300721344070825f18ce05e46ac4039850200e475583c71d1a13440d2806d1a761d4436d8657036d) (q (ReplayFast.packedGroup 6 0x4ae0eb93028127211c049812b0126211c0d2814912a20ad44de85870c1505264f081a502924a2c0f289df0c2e06a42ba809305520f043df884703a214ac4a889d1056a2d545c189bd13b20cfc46289d5206e1fea0a4c0930292211a0d2c62901260aa48f789e30552211c46c89510ffe0ad44db89bd078a270c7cc89df1df208e48a94149936e0aec4a8412b938e0af44a8409387821efc04989df02560f8c29b89d08257024c4ef83c10f7e211c0a489d100be10b403e8ceb02920f044e8809313be1efc423805f027a278c09589c7085a054c98c89e100fa07440d289bd219e19cc32e8f4113b24be430041a5858a32ea0a9c05f03a21c9c39486710cba05440d184168293052446c809313be087409589c707821efc42381d1034a129c393867106820b1c16289b712a226f4082815286830f043df884703a2024c4ef821d034a129c394865d0292236409589c7046625444f0805d213e32ec7a080a1232a0e1438c89d8834b052446c809313be04ac4e3845b08c6117c4f18f9713b9052604989df13aa04ac4e38149210e2c34254414987821efc42381d10126277c10e84a70e52197439386710256271c3b189bd12a2049c02e90c513b605247a080ff0349087630b847c834b27647338414812704ac4e38093173a069442383c10f7e074405489d100be0d0410e89da834b0f043df83d9173a2742049c12b138e0794314884707821efc4ec8b9d13a2275480f90bd13c63c5c81889dd086a23644ed836b0cda19cc389865d0e8a4a5c81d83ef01260f942084093908e0f043df805f0ee6105c06780a5012608cc0d2853513c104ae1e087bf108e07441838405061a1b1c36586710cbe1b0425b83ed13a2017c1b589db086a04ac7a089d913aa10d49868881217a236483989e313ba0fac94b412b87821efc1f283d913aa2764440812b13c50fb625b83c10f7e211c0e88405061a1b2c36084390f1e23641f6935320e6275423683eb2146277494b89e287db12dc1e087bf108e0744202830d0d8a1d04365867b0d860bdc4ed841b07da116c98b43ed908e04a43c788d908721b0433d87730eea0f043df85470122024c4ea90a313c64d4c30a846d13ba055c89492970b5e318489390c902020fb479890570ad11e3e9a689d48a8f10e41e087bf1ea6151c46c441b908e276c094849108720f043df81d10a8e4d4c46c845b083618ec0ab89dd08da275225bc9df0f1e12dc4ed478f908e0f043df89df171e27440e884050b0a204c810878f13b210541a681bb1ed6278440a89e30c3a4c749b3827c902b11744ea929d13b91e3e30d83c10f7e211c054878e90270f043df83e707ba27844ec8525265114de1e087bf07ce11f225bc3c1108e1efc09484290cea254223ec4f113c1101620289b705d20bac46c80f713c5101623e86cb0cbe1b1c338830707821efc42381d1096e278429b89df080a204c4e8805f07ca034c2ee81a3029203fc0bc88d903c23fd2409c53713be10e418384050c4e3c5c3e8c1a918221eee840938a8a6f12dc4f0861908fa1b243a286cb0e560f043df884703a20f9c7c5845b25f6278c17090e90ba2270c4ee89d50a6e40bc4ec44b7908e0f043df84b713be2e3c27889d08f1f4a944a844b788fa1b1c338830707821efc42384050f1e278c17688d903c245bc4e8836b096e276a3c7c57523c911f618383c10f7e211c0e883131e8e18544ef89e308fa101446c85bb05d2303c4db44a993c611744ee441184662782202c9c713864b64170847d13c504ae4e389e120f242f446c89dd17de118409543c1846a1e3c3e8822d108e27840e982bd22e61b1c36586710e560f044e88411050a277c63189da878308b420289b70f1e08d44f086190fa2211c15e8071078226f4093925b13be12a48a491c907b61eec46c44a9845a496c4ef878f0fa2211c15e823513c210a44ed84a919c62762254c071253210521e0c22d078248ac3c782350fa2211c15e89e122e61b2c395861903a6496c409919d13be20cc25443c1880a1e3c11a822d0fa2211c15e89e122e61b2c37c872b0c32074c92d89df102612a43b284250852116c4ed92e3189246744e08f1d13b20cfc845851707820e3c8164813845a496c4ef8071080a26dc11a89e1108e1e3c1ed89d9253210548f889db060a2362202c22d1026277c40a878f046a1f4442382bd13c245cc363867103a6496c4e880630756054420281f302422e444de4815884a4da2409c78f046a08b43e88847057a27848b986cb0df21cac20889d100e2275494c8813084a10a44ed806f01aa0cfc4ec851707b60f043b2838f08b60eda409c22d0f1e08d43e88847057a27848b986cb0e56074c40989e300e240f4384923d11b2116c5654813845a1e3c11a87d1108e0af44f091730d961cac20889d10aea198c4ed8429236e116c2f147fb937610ea3f8c26114d91fbe15b89f68eff22c43bf893a8fa308b44a847078a2e267a205c1d302520a14215866d0ce21c1c363931f08151f3618f89248f83459c45847bba3e227623d0c2e325411e3e118822d138d1e16440859f14651dae73a8e6d16a639aa3b0c155059d1d763e089ff13ea463c5034751935e260c4e9898e8903041404c4095812a1202300c0950c011cb604a90b489cf02542734079812a01e2380c0951409035e04a80d68d7b025473e46a5812a) (ReplayFast.packedGroup 6 0x100e2a1840707e90e8e4b2842915b22bba07cc451080502fe05f80f886971f941a58adf07b21fe21acd22b09ca0f42022c04500e9065e25a8eae82df10340cb8f6d24a6297c1ac83a302dd12d636d864b0f2d104e26f8412875b49e41d68a3a891b287466c87c5157627a2199c3330fd22b1453c9059158d11fe92182aa87f301fc9c080ca874f2ccc034426d84de09b43044365836a3f948e1848c80d30e9c65f806922163982034ce7100d214cc69480291cf20e9c65f8df309f2214494384b480d339e426883a7197e39c497b8e6906ca34a47298df31e9600a403443a79cf234a4010805907f20e9c6f98e53091e39821d3ce71197e3e841d38d2887f332fc1fc8d2908fe39c21fcc363197e39841b484d507f239a226ac369090a39a223fcfa1074f37cc7298e7909f23e1c7d882cd0cae387c39f827b1f0a39ea1bbc5c10b7a4e2a0f2c37703ca230a14ed29917210a666328790852f1e4c4598867231e2292024c05108fe4eb41d3804900a20a5c270820b053a0a6461d828709c2014410581372096086426a81210782285c50d8c0110aa28744ad87c50c2e10a45fc43a780a23ffc02892bb0b360a7427080f50b3a2e5c2a784e1053a09f47ac83a583de15da024c4e100a2082c14c829d026e03ac14b80331f122e5c00e8049145a16ac88b83a5099a0e847e943a580663414803833d21824612024cf89052e0144825822f09fe1384105829d0b564eb40758033172e0a6409b80490066007462683a7074a13348c28d0489ff0144825822f275a0d8c14b84e104160a747c48c3b045a00cc0dd81ab08261cb4866817304ae0dca209c38108251356270805104160a64825825f052e089426a85c509d3097c7ba44d589c215f202bc6fb00ae135441d44dda03201fc04c44b79f361442254c7890f55042e08585cf17f9128e013802318e5125694084010581124e2e58e9c84831c14120448d849e0b0223bc1d90cc10dce6938df11ce6397404284768197362c67e80cb19060dcc8858d868197363c1b98d87019600847d08d63091a361427c8be70cae0b3439f8d751f0a09ec304449198d23bc21b9ccfd0052124c64183730921124e01488511b120d94248cd8f1b0a33f46b1848f89a21a4a246ccfd1f0e358a147c1f50eb617bc147446989be4df2208c5930b3a03d219dc00d13cd09ae2a2826b2555086e76d85cd1db9081e29e853f055213b42348b9f040e08bc10d84110a7a2e7c29f85db17be0cea10dc2a9046608bc92f82aa840f13b415480f7046a14fc29e846904fa4cb4103821b173e13c403e822f11423f2c27f880f076a3fac47e8bf4840f0aa4103447d90d243f2103c23509e201f427684f1045e081c4aa4469846a13c403e853f055217f42c3822f092a2552233c2390ec1119602e81c90d8e1b2c338865f034e2d6c85c442fa5f215ca213c7471e064472022c045008e19da210c8350566258220dd16d0aa21bda208c2070c063f2a207c201186d054e0a984a287f322840b843f3a4ae482c1cd9257083e06ec57543f180224de214dc10505d2026201dc51109e5006614d84e9041600642b54031806200ea1f7c0310cfd0be601882f887db00c434041a78062069a1c8c0310c750d4e01885f0868f00c4398434397e22322199cac5223e2b22193cabd064a248a07ac54f099900060009150806300c41938f8907d900c65b680310052123c2468c4f01ea311c1f7875681eb0fb41a18c3f16da00c462784d10aa2124c2478333187a2f1c881844501ea0fe4571839909ba13342cf84df08410d0e5b6803107e61b7c36b8fa9189d00c660d88bf006105b678c8ba480630d1c5b68c1b064e05b41a18c4702f60d4c19b8b6d188e05ec1a98493092200c41c8893108664d4a1c8cb6d188e05ec2488097124d00c60bd848d10561c0c0188b4502860e1c62143538926123c248848d07220cd498b8933128a25041cb835320b50e46249848f091a245c48f90bd12390d0e1a1880f064e124c246839107e224cc0bc8c0887e30ecc1f69371069a0f2c593855121e10e46247849108da0e4404b8b108723124c2478afe86870fb419384930e062dfc19b80150062310c5a28143085e30fc2a8810f22560d0c44d416d87da0c9c249848d032a0e443818b7f066e00540188c43168a050c2178c3f0aa2043c7c8912b02da0d0c45343918926123c248848d159e0ecc23a847b066a2c2459293510a6243b41a1434796da0d1c60d837f26c50d1e6178c1b200e442c5a283470dc61b8438e86ed0722313c61e83b3188e3024247848d02fe17442344347892612441a343ed96da314c62783f1188e172c1f68c1b081e0c9c8038493091e178c58293931639103e20782731811103e2e5848d1aa21c7439d871f0ea61d9c3b443f198a6313c1f88c3f099e124c60485cd1e0230f461c8bd904d24e745e143f1881e306c1f88c3d08ca311c1d98fd287e3124c8b083f10ddd103e014870c880b15543528fd1081e111c13e43ef8dae05ec23343ed891e123438d92f086670e44374833286d710d4313939486831a6c3ad42bb85ea0aaa156c4f324d23e6c2b940db80e2077415d823101b60ab215dc2bb045a077481e808885770aa4358421d885a109c456421ba4861de44cd8e6683cb20b4558821a834b08d451c8235057a0ac44354149929e27e44f882e1143d))) (q (q (ReplayFast.packedGroup 6 0x418c2d68466866f0a1418bc3170356188c7cc85750a56490c462938324561fea142c21907820a1218ac8b303a6079c18642858aea14ac0234213953607ee4d782bd1165079e15e89ae83c7179c2f6853883b72c7c5c78ac6839f148c94b843f20e906c618a81e682cb199422691d6826f29dc49082ed120902de17784808117073c3d2404781ee18749468c0b0bc616ec023880f275a0ed405e822901162a1a023c1b1222e2dfc11580b7219a011c09b8164816f02dc9ae41b186d63ed20b2ca6106963fac728413794c22fd205bd03f017901de03f8bed019501ce03b8aaf132e0594542889d057a01cc05b84250856189c570813703b63c5c9b481ab035a1fcc11b8adb07b2228456b852515d60cdc08684fd0b1904de0b28a85132e22740e98077155e04dc04983c1045e1fcc573861916aa0eac56b815183e602f209bc077155e02dc44e842b15c216140b28a85132e0af403981d300c64e3457382350fe6029c3909147172a4dd45748a4303e6125c99540b7826e02dc0b28a85132e227415e8077155e08bc1168ae70fe618640fd81a3254904de05b807702ca2a144cb889d057a074c5578063012604dc1428ae100ee05945428997113a0af40398c63016e01dc0b28a85132e227415e8073155e018c03e843519d504de33986710cba1b1c39085ef0bc21fca05bc07702ca2a144cb889d057a01cc55781db012605443f9823707b218ac56b852503c6290c09b8ae108160cfc3c3933d1ed60f2c05b8c0c826f265c03b8aaf02ca2a1444e81db012605443f981e3148608dc1ec8ad70a4a0af4039862b0b2209f409b81b1086a2acc223932283c70af4093932f03ea17a42f5834082a3076c049807702ca2a144cb889d057a01cc0e98aaf00c608d40f18ae721ee0eac1eb86c703e607d456b867114860a140a88ae1024248dc29081c12079076e03b8aaf045e08b49ac407395ca01cc29b914882cb227411887f30456024c0538077155e08cc57383e5132e018428c847715ca2aec2bd8a4280ef265c44e81650ffe01dc57281d503b608143f9805d046608ac5738b4d0126185c5bb90c514860ea457042058462076e03b8ae5132e05943ff889d150a076c11a83c1040a01c48f89299124a10541828ae0840b2b9c5728f470d961be456b92c11e92417c8a48a43067e1094585892c83b7265c0b287ff00ee2b945428f470d96197c44e81d504be1fcc1b9805d08b608142788ae7169a076c0b0892d01fe0e8c3e64077932e059444e8b9d150a496c3f9807709e22b9a03bc05d03a643dc365865f06722b5c04b8ae1025215ac03b4165913a265c5058165046208cc11587f315ce084c04980a7214a01745728fa5265a2b720b2ca0b113a265c54281d3057a0d645728f470d96197c0b287f300ba08141b9845b25f62b742788ae7169a076c0b0892d01fe0e8e400841486e7227454281d3132e0af45728f470d961cac30d84a709e22d320b2c89d132e2a1415e835915ca3d1c365872b0c36074c505823502ca4bec2e3866308b613fc1d14165950a0dcc7cf845b15ba05945784373846a2b949608373236e109406a892c86e7116c66e8adc86b30d6492d87f286b32a140609105132e227402e82bd045e2b9c87b8b8d0d8d0ce61ef8f408427429499685c6840b1fcc56b92dd1e81073647981cd00c601843c941cd8f6e017c41f41b1886a4d4a037cfbb0c4a162c63c8786809b08140268358808f01c45f18afd0716011c7b98071046e4054017806f081e3f32037c02f05b201c457e838b008e3dcc80a8385046e43341b1833900b201bc0d882130d1e1a3432f86c9091e254c54187d706e607347a0448f8bde123c3fc45efa1ee2272247c1d7062614ac54441b1935e26543d9900b12fd01de5eb892480df3dcc0d88110808f01c45a6802f00ea011c038807d06c6046c03b833900de3b2424745db8dfe40522e5c1b5035a1832247ceb31d3635247068ed70052123a2bdc2c51f31157e2128f82897b117460e410382063cc45e644bb8b02157a100c011002e080483044af8a2e185c1e1423fa45609fa10bc46d095d042657e810907123afa084c57b1ab600bc1b182d9202a3a0412f82791d56386403282cd02120a241458fcd1bc50426042823f1e961b44375869f0212085a11fc4bb097a085c350823e8af718241b183891d7e356c70c8eab010a1b3c8598b468647307c60a4303866a0c8c7eb426d80720b6400889be84c70c0c99c40f984da098a05fc0bf01f1148e82387152075146e1cb8bd2892f125c2dd86070a4625f21a3c3470a2e0f7c29c43478a86133c5d08f2f0a361cdc1a386fd0af60fd22e2c52b2759170e697876b1989170658f8b01231e2a620b0c2bd02c116f69a6807e8b1f170c280458985de4dba00cc5f5003107a60f48b8687570af41d5426d84da163a191c589064507360e481cc8afb07ac49a413d87c604f20b0c1d302c115ae15c8b58865f0aa419745518e0248522a3c3631c8114fe0548b028a6f14dc11a8aaf07c22b9a29bcaaf07c61fca254c4a92676255a298c163048a0b5218fc92500fe0c7a288c0a70d1113fe0ee80711ee1131601a872c8747129c1d188a288b313142ce8458863f0c7c06544e5870e0eb226ac1f5068112d653f83e3154d11467ca8f8a88433c543bc440d90be10844b9404b8b0a10dc926804b0039) (ReplayFast.packedGroup 6 0x1ffc055805d058a292c09382fb07de029c06a4103817e2874057893d05de137445940d58456024a066d01f00e502fe4d7809f101602bc49e81cb017e2c7c06a8a9b058e03345918575076222cc1428ac71496178c1f1842d056a116c0a940cd916602fc58f809f101603341f18ac704ae184c06a8a9b058e18a412f80af127a1e043c1822b1eaa024c0d582fd014e105458a923f025214740818f1b14da122c58d40cd81aa2a6c05f8b1f135e027c40580af127a072c83e872904561974049819f116502fe4d7809f116603348528a9a815f22cc09280af158e02fc58f88b3030e027c4058f99045626bc1548093014e105c32d86590d5a1a643b1814d149502fe459862901ee2c8c0578ac7013e202c02f813d055247ba057c8b3013e02bc05f81d5163e18b42af40bf813e202c0e881d5163e18b44d7805d030e08ac04980a701a6196c3388f99055207840a7904901fe2c540c88433012e161405f856c815f02bc54d41db81aa2a6a0eac073013e202c0e8818701aa2a6c07b8b23161a2c6c87487290cba08ac04989af033f029c84e4187813e061c0ed8a9a830f027c4058187158e0f8c58f818da71e01ca0c3c22b030e2f5c58f4187812603dc591809f093a095c03989af161a2c6c4598187084a48fc5e482c70b0a10541a692311cce06345d6838c830f027c40584bd0e461a6439386ad013e202c3b18bc914960aa40a6c127051d049654d809f015d048e11c84528207305c03983971635035604f81da815f03344d7409f813e01ca055c07f1d9e032a04fc23111662a6c0e980ab1636027c5919067163e186c05780f7127a47ec39786cd03ce0c4a057ca9b013e2c8c8338b1f0c3602ac58d88b3084a02bc91f852b00e2082455980f7143a40f4845893d1d9e0ae47e2845f0fe1027e54d88b3135e0af404f40af884a22cc563842d26d22c7a04fc09f084a2a6c30a80ab163622cc0e980c106261b2c362867b0d821d04081893d261a2a6c04f80c1116602ac58d861503a60c4c365867b0d821b143a08103127a02bc50e82eb0d861a6436684250b5e0f0417e8783163e48fc22e8ad1085a2bcc7988563158e0354581851f02460d4a081c5af0c2a074c0ab82ed08c2148c5f781cf0206060a04fc0ab163616bc54d86150b9222cc0e980c104260c4c36586c50d821d0404f80af127a12e417684610a46073c081814c815f4bf45c0409f9536185410988b303a60c4c36287410d861acc365867b01562c6c50e82eb0b1224f404f80ff16d629b486d8fa715a2116c8bc8b1e813f22cc0e983130d861a6436386a9078225340b491cb00b2049c58a91f114962c0c80681f3013e3122055ca9b03f64dac05580af024902ae0558a1d08e64bea055c0af26d624f454d88b3030e2c8c8338b1f0c360c148e38b15015626bc0318ac6815f1094057846d0fe9061e4598a9b0b924dac15c8125a73e3fea091c21f201a135c2be40af963e22cc91f842d158e02ae1188a9b01560e741cf851b160622cc4d78209057a061c057819f024a0eec58f83030c361094091418788ea11cc23684451ff6109455940ab8782146c58180ab0a3e0864459807104622a6c4d7903d076e0af4925847508da3fec591893d163e1094176818706123d740fa8a4a830f2874459893d164601fc05b412580e20b7c0578b0304622a6c0cf8b1f030e04920cfc4330fe9061e05782df160608c40c38a9b127a2c7c4b286630e462c8c7fd86b30415061e54d88b3127a07241e08071084a1fd458f861b0b0a04943318b2305da067c0c3826516c1067e54d814502860c3c66086c305861a644d790af1495061e64581470072032a092c61b127a22cc1e08a1d00fe3b3c0c382b9191636d46e0926704c21b0c7d8923a815f07745c0818f21862df40dd80af07760c0c8d78bad06fa3a22091ca9b116607541e080c10f0624f42318b230cc6287476782e92392471c15c830f033e048c09286c324e21a640108bd1043d0b7e1a6839720b5082e1548c5b1e4a40a411c90d114d9076e4d788b3019b01cc405805d057a075c18380cd163e076c7a386cb0cbe0d041ac8675057a202c06681db03ae017458f8f470d96197c1a083070745033615e8307269a24f4066820b06e61974364875884170af440581d7060e01cc1b9861505da1d6436586c50d821d041058b03217a2c6c29184610b5e3bfc0e7420b857a1d6402e82f716e60484093812914962c542c88338819b0af440581d70696033432e86c9208e0c3459182df05d229b450e85750c410336405834b00ba0af40b981d7060e0c5406680930142068c054856b160643341e78a1d067e082c563840b00e62c5419b839906ae11e41ad85e28417202c0eb83150126017406680a9160643340d1856b143a02841a587f706a24c5c21c845b022206ac1058a6d05be41fc84c90128417424410580bc8697017415e8b1f03b6186c62881a3014e02a433a809306962c0a1b9c80b00ba2a6c15e80731646075c17b8785163e076c7a386cb0cbe0d041b980c508ca0e8e0948b15263608da1b9d14906b308dc1a5d31b247d0d064058b0304ae3d0219cd041158e10cc20f83eb270e2c6c23683f7076e0eec1ce8fd6866f2a6c25c80cd217a14fa18ac0a726e50a161428315066e2a6a18ac30701ee3f8449e8a6d05be0c5436186b315360b7c964861d0f0e)) (q (ReplayFast.packedGroup 6 0x4e941c781f8803b22c404d8a6f224a017c54c8077164229ac404809f01fe286c15c90e30d8e19c405f8af507ca2b14132801d01d610545898129014902fe07f81611359026e50d805f1532202403b8a6b16424924045809b013d02be9c98af4814b42e44d6409ba1c61b143a086c30d6616c404c809b21b62c6405280728157427c4d640a588ea065204dc6190baa116c0ca408b813e202402f8a9900ee29ac49d88f70d8e1b2c0458a1b00e619ec338861911620ae43d0810508b626b443c81612172109457a83e5024204a41db83bb158a2c4c1cd83990605022e02f8a99013e01dc5358809127623dc36186b30d96197c33d815507fe075c3bd877d01162c842d8907b21a201cc11c809b177e2fbc0c2818116022c6422d80ff01c20e5c16085610ae210648788503014a0f9485d905b06660d3c80b409b927601dc535805f1532027c40488f70d861acc0458b2121a208e403986c50e820ffc04d89630e9612cc0bd8b01007202641cb80330155026e49d807714d6017c54c809f11ee1b0c359808b1642434411c907b00e6097c362874107fe141401c81ef046e086477586950e6a44246308b1901360e5c055c2a30a15029630c87ed20aa033c05180a5042a031c858409b813e095c9af8b008117017c54c809f00ee29ac49d88f70d861acc365867b07fe15d40aa85e3181e116c2d68fe302460b3a03bc05f011601dc04d8c251641026e4048a99013e24ec82386c90e8a1b143a086c30d961b0433d82ed0b920b2c30c81d705ee1dec8bf8b190966120c2919297039e31842d78dfd2252038c1a3875e80ef022c03b8163242e1eea045c05f046e017c54c88091162286c15c85c11162017c54c8a1b0572027c30c880906421b1c34580bd03e626b402e821080ef2b1404f805f1532186440481d7135a4d045aa8093160202f40f983ab1161017e06a80af00be0334055893b01360b1c03b830710ce022c314809f05fa146405380d925e62c847aa89ad0356017498a8ac5020629ac17380bf162610549b0843724323342081c629058e1f447aa40d98432017c055809b027a292410c82c7060e219c29589ad00fa073419540af8156026c163807700be0c1c433809f084a08ac4d680930a3202bc8888629084a026c163830710ce017c03b80ab135a08ac049809f0a3202bc2d580a705fa01747aa81ab0352033449d808b25e62c8498a8ac51922420453580bf16261054184825716ee292205fc5b102aa04a45ae81a714921aec8ec9152815f15e42c385851492293c15a84d48157026c1638077019a017c1838867013e02ac06a858507ce14640538b43084a44448c5847700ba243a055c07700be027c1158093060e219c055913b1685026e03b805f060e219c066809f013602bc05f88e7126e209c09493190e4e19c4465805d117502fe02f80cd060e219c03b809b015e027c03f80d9020a285c21480be81b3027c1f38617060e219c06c82a9058a24ac52289a91576035206cc30710ce032c05f842922761ffc50b40bf84562d0c04940af80fe0c1c05788668137033403f807700be0c1c433809b015f24ec50d8105015e032c3ff89ac815f041415482c5135a292409380be813701dc1838867019a027c04d88cb01aa02ae053851907ce017423b409b819a01fc03b805f060e219c045809f015608ac049809b020a040c04c82c505c602bc05383e700ba2ddc7d28a2b08b62ffa04dc22b012601dc04f83e70c2e017c1838867019a022c4ad848d1f26026c06c4103860e219c082809901960b8c3ff80af92ee2ffc22d84508157033403b805f060e219c045809f01aa0f9c30b80ab1f2641f2055c07f060e219c0928a1f136201743ff8b770156032a03bc0cd00ee2034081807f17da02bc04c410380ee203404f805f1012185c06687a3060e219c11587b701261464081880508523cfc39387230d5a053c3e983c50f960ad4096414f8d660b9c2d882f90ec215fc11c91530f95040e02f8809013e0c1c433822b01262c1c3f485190c520b1c7aa81ab019a1e8c03b880d08c6022c20a8257232501de08185bb181e040c2dd80cd0f8a1edc3ff80770b42302a081c0d5019a017c404830710ce027c081852b160e1fa209ec2c7062d040e3e987a300fe2fb422587c4819b03dc066830710ce077c3db822b01261d8c3e581f5265a1f143ff880d00e62c3440381030fa609547fa410384761adc17240cd860e219c04f80cd0456024c081813d029b03dc4d8413d80e62c344d5845d08a1040e053876307ce185c0e8805d15763e4c7d2845b01ee3d3c52690e9148d0336996805f060e219c04f8a1b045626b43b1809300ba1ffc2888a4880bf063485280cd00be2e7448c405f860e219c0818bed00be0334518836311ce232c03e87ff1ee616a465d40cd813e0c1c43380cd020604943088bed03a204144ad8b9d14024c5406a4125927e041450f41039f3201fc066830710ce027c15480ab013228bc0938103101a42e4115866d01261a6428c93328207026409380af017f42e433686990d560a3c06a40af8f460bbc3e240ab858a23d452680b713d1027e0ed8629135e049405f8a1d013e202c057893d039622cc3ff80ab00ba0b140818a4b16464e0c23781270b7216540cd933f0ce619741a04125815e24f458d815703b602fc50e89af013e202c0e588b31d9e) (ReplayFast.packedGroup 6 0x2743a786372526159406e8b3f1c7103ce26785cd0a8a2dba06dcddf1bc237149ce8dc8811b3e8413c825f221600ec29980db01e639cc6f88e511cea023470e40f381e603ec1068ced193633bc0468ca881f7377c6f08dc5011a3722079cccd041a374a06dc22f1f4209e404dd0631f7501ee7398df11ca239d49168e1c804733b48de8ccc8017038406d8fa1006e0034885800b00760a1c03d855d01f614b45ba400b807608ac116822f2216086414090cd001618246778e131d42353c76f802309f205e412c400b801a442c9d68387075a0d8c27082810a1e026c7d0828704be002c6db8da91b6602642e688b7080e10046d8400b875a002c0348ed71d3635242e681c7111622f44558799061602fa005c425075a002c09285cd021622f42b388ab0f321d4c8f68710801733b47088d251a9a3b0c01181eb010a00fc00584011da1036e07980e1024600ec06d412797563c0c8d840db9f420a1c0938e9f1ce636dc6768141041a377c7dd809b048a036a093cfa1050e049c7dd850900f5049e7d08287048a049c425807a824f3e841438245006e026c7878135024a0eb420080cd1252036e093805f046e036c4164127846a08cc1038c44824b3a846668e510132133c80184011d31048e00680e0823f46245ea93ac81e7442c070cd3d1d6a3a14700811f1b46009c53280e11d6e3dbc2e6849881c30384716827b0aa6047c6d18a651a7a009c7008eb5186a0b2c829825a81c3047c6d18a651a7a009c7008e851d6a099c88682cd036e038430f86970d2a3adc8bb85c90cd21a8c35f85410aee03cc11e82f100720acc72e411f9d6a380427c8e8500663e2475b8f6f0b9a07c412f82791c5a15149cc410d857a21ba081c37f05020fc42c18a3e81eb2114175883081d74e5c071c7ff107e0ae44c140d981322fd47428e9f180a33346fc8d330062113a068cd4b06ea01941398d7880f3122424183b51ef60e749988078819b149c674405f846208cc02f407b925201ec1068ced199a33bc6448c771e3e33a203dcdd31a16377c6af8ddd1e3e378203ac017002601d201dc03b09e2203c2c9803b09e22bf42cd853d09da0cb42d0822f01ea043403d827b0c0500ee01d823100bd01f62ce83b4807701f4066823701a201cc06c880f00fa08dc06680d100e60364279859b00760ed41dd84490bb212da06cc0710b36167c27780d9076a0e34271841081b308247dd80e312d60362071c52b1f4103662d0837f00e240f41b185930b363e8464885510b3a28a45c440d588aa0e9a068c07d046e01c4068903d05a90346068859b177a033407140d1819a3df4976900904f63bba066c07d0b26166c2d080cd09de497c2a9938b0b3a034406a82370e16036484081b30c9e490a06cc6530c0604bc15240d58b2616842cd80d5248e0a9206ac5930b3616843018f5503524202068c07d0b26168406684ef04f6497a066c5a10b2601f42cd8afd275a0a940d580cd0b424eb427987790b3600ec5f085bb176903367aa829d046d01f62c985a100fa034406693ad045a0a9411581bb177503462968225037d033603e84ef01a203342a9938b0a5a163c9a240cd8b4213bc0688593019a166c15082f5044a2e5c2a783a481a3164c2cd85a108221674112815e80fb08642cd85a10b3e3e24116822b00fa034493493ad09e600ec4fd8bbb09be06d40d681bb052a14ec07182d501aa218c23f81ef0aea3c1c0f2829081ab166c2d0859f014a036427380d5089212da071c27b1211036603484b105a620a206ac4b70f3610f472793011bd903462cf822d00fa08ac7c482190b26166c2d084ef019a034406a81b503760a5405a8227055e03640658069014a050c4168d231cae37b49638e5081b313bc08f90170b36153c05e8593019a167c2d0847f03ca09ec0f7832317ca0ff420d837f150e2272068c4ef045a01f41158f890b36089477884110bca25ac2d0859f01a103562d0859f017a08a4294852d1922154c19780d1819601a40528143052d01f603e83fb202a00bc7e78861192101ee2d08171045e01ea066c56f0a5a0d72063c1ff0d0e448a05bc7c30be6200c05b8298817f02a4057c5170e86410a055c0a907ba0342052c0730156203c05240ab86c6330c055837f196a32cc63887330daa00a4268809d192902ae6618cbb015632d41c38069015e330424f8cb30ba23e24065819502fa24ec3c2893e815f02ac65a8cb7198632ec1d98cb918e2021c1df91610de6195c6598c71168e3e2406540ab8652167c1c640a5996a32ec0528c710052330c26883310db61b5433586571f12032c2cf8cb3166a02747d640a586e2167c034409b89c23e8426585c4811716a4023c22d008d01de825823f002e2a1a00ec01d01ee022a00ec08b00ee29ac04f805f1532202459090e30d96197c458801d0342057458c807308ea02bc055401d80ee29ac590805f24922a6440490e30d861acc8758239003a1b1c338808b013e026c07f80bf11623bb43728a490f82049c05240bf94d616c487186c30d660b44875825f0d8a1d0434c86cb0d8218643bd877d08b6175c7d58f3100e6140c2a2856908ea1d349d286eb0a2a130c4d6874703ee1d6a04dca991012438c36186b321d608e436287410b62027c0ca845b06de3eaa00ec05f1532202403b8a6b1642438c36586c1011601cc00e845b08ea)))) (q (q (q (ReplayFast.packedGroup 6 0xb46a48d47008a350c26f838102dd011626983690da6448a01ec271130d00b669380071a0600042699002804b08341b480c6800f349c0168d490b3e353c000800718ee009401e8f7504be09e468d80450ea61b6492c836306d24eb44508d42808b00042699108807b0004693800718ee009400283291a1605c4106803d01f61b6c325804500d503ee693800700020ca40b8802d1a92167c6a78c77004a4964022c36306d212146a1402d805a3e246a7402d800e31dc00084d31d5e1b5c39a8f7500da09e468d400780023e2480a88510236353c12f82791a86352468d8367000e4ed41448fcd1a15003e0168044800b003c002811b1a91003e00780050b523522046c2731a65003e0078c771a4e050468180011a9e134c7ba825f04f234cc68d85451a9a4e6c688400f98ee003c69381411f12340a007c0050b463522002c09d000a349c0a38c77028a340c1fd8d0b1a4e00044288d431a660d9c13793b51336346a002c5db18ee050c7bb8d02800334f4407803b1a9e03ec6a481171a4e34f488580051a0631dc0058363000235342e68d328003050c13885670ea619a43248000800b00ec6998d4f1eee349c005826f01f6352469e910b18ee051c01f808d1a9a133c09185650eaa18fc15f83070ea619243a686fd01b61bc461580050806351c0078558824715142a18d1b1a8e09e45d64117801a34f207dc8111a79039665b83bf1971030e9a689fc809b4334026401b8036004c5ba407b8faa1ec415e878c80b349ac1a14003846a000c0618059253208c401d807b275a13cc92184df101e03847b7896b1d8e039203dc0c300b208d407d807b08b6000c11882a90b524da4966810b8b520cea07dc07b046a000c0618059007608c481e800b06524eb427992691ede137c9b280fb05b23ddc2d485a70706004c90a9369150e3ed207dc00b0652016494c924301ca0da4763820d1bb50396060886301f501ee061822d0462000c03d800b06520eec0728063113901ee001880f0186016401d822d0462000c11a84f30bc60eec26f80e5133a01ec91a40c3818601c463b8003011a322401380c1007633bc6768c9b00464b2a061c071018503ee69391bf1be1030e01d8cef09a6030463b80290046326c7608cec800701c41189299207a000c070800b1f42154407d8f8901b600fc13c83e9018503ee0389299207a000c0708fa10aa2002c07d8b3b119503ee03882350006002c4d7822d01f620bc28c9299207a03847d085511032116c8ca925b108103ee00180e100e20034272400381f6000a077c033022e03bc35e400380e2049c1b180c102163e2400191bf1a66353463b92cf1a9d000e0938363018237e47088d111c261ccc01485cd0db61b5c79586570e6a13040018173022e379c134856481f701c40938231207a0d8c06080ff00563c2c7fe81230db6195c09681251ffa1b5439c86db0cae00ac06080fb224213e48a68f850b9219f46a788c304f60b52091c127024504b60608d4d22423842093c32900763dba091c00b06c603047fe86db0cae048c092cdf91e663442091c00b06c63ff436a87390db6195c01580c101f644846a684f91f0a0272085c07106c603046db8d031ad6298c64440fb80563ff436d8657224234ca079d381013103a603f877f0195039e43682e10819039611a889d1316273c53a8ab70a324d6a06ecfe521260712007c329007e003c0a640db87620232061c0c3019300ec1d840c3a21633345168f771d3639440a38844807f00fc0618f8900f701ec2498ea081873a7c01d807a807f0234070800b018600fc064803b06fe3a442e68ec481930dfc761403f806a00fc76b8389067a33b476580c900763b7a064cd4d00423a7c0048e73028e30ac13786470c8a1abc32882bf05da2e9201fc03f0076442c011403f806a0cf4064803f1d2a173401d8ecc819334cc2e6809d8076353a01fc035067a0d8c01d8f77010e008401f805906360cfc01a80c901b630ac0a386450ca21db45d2809d0c65036e74d85cd1db1032672885cd0b85030e07083870119027606e8f22811b4d8c070407b959a086a033d01717b501961649299054d002e00580e1001a003e02f8fa104f2097c885803b001e33b464d8ccd19de4e74654400f811a00ec5168fa104f20a0403d91d3006a08340328e9f1ba637e47508e9b1a663a440a3831b007e003c34b873d1dd644d410c8e9d1f760cf4151400f9a6600846fc8085180a3e8413c8e251d3e3d8c07f86490caa003c03380e501ce030406180c907da08dc33c82191dd61bac8878737226a060a032c03b1f4209e4046828100f608347b1825f006a036c27093ad0a1e02747098d4f1d8a3b7c032910d010a008418d803f0d2e195400780e91da6461421e8127238a3b3419e8edc813b28b401d808d1f42097c13c828100f6083406d84e1275a143c73b91d31ec602746258e111a9a3b5c71e8ec3059a02140108147063600fc0798b991f66190434b869500ce003c35180c3019203940738b67034e0ac43a4853514b903ce13c8e3d059a097c01a84fb1d960cf41798eda813b28b401d827904be00d42e684cf013a15140798565097e13d427b84f90e9a1d4c3a781c31c1634447048e0d0c62192439c860f067a008401f81470692383c03380a9015e2eca04ec4cf0b9a3d8c71a8de71a360c6c01f80850042) (ReplayFast.packedGroup 6 0xef411c806b111a01bc2e4803105523d1c36586c10cf608c406088931efe148c5fb937b039d01be11a926926fd01ae01882a91e8e1b1c354810504e9011601882311246015c1e6404380620aa47a386cb0cf601c481e804300d60114504805713dd01ae018889910e2015e2d08eac808b453c5648ac3206e01ca021c07123e240f40228a0900862262022c15500620aa47a386c30d661b2c360823105920a2403891f1207a01144fe884f206e280c471845f0b6611047a284290481011603891f1207a2244021c03105523d1c365867b02aa08c400190c908b614dc24f808d185100f601c8031807a08c445f8030807b01c494c8231006201b401e804324861384022404386c601bc001847d07c2069201ec045046200c41b18071046a000c021806d0182137c26d803d131a0f54031890319690116118803106c644e2021c00300d20dc4035403d846a29042348ff08063010c04a804500e24a6481e822d006200f40368003046a0c7c8f892c0807b01b400182ab037a0aec23f84150b0e00f427f80bb078e4d9400b85f70bfe49ec1d7403180e208b494c80450086015c05982ab08fe00f47d0904b00620e32059c0451f42011405980711eea3c2a059c057008a025403f80cb00e240f40f880cd0026207454382da80af011404a84ff00da3e847bd4045808a01ca018c0170061011602180b300ae011404a80c8819b392c72b8ded17d200a40168d22819301c494c903d0aa20ed41dd822d00da120c1cf917f077601b453980712532000c11a8031156601a46268ad51452235c19188b08167010c038903d2532011404a806d066a0dfc01d838700d24d8488b8b170aa21254437833d245d015e04a8043016601ca022c095008601b40018071046a13bc94c822d00ae033401e924321220bd48ce81f3033a08e48d1804501aa26bc46683db134e25d42a480c8808b000c46d80d9008a242c5498ef914ad0116001823507b601144898ef914b903665478aa914b6244454f89cb21a204a447c86ba81ab0af455880c910ee000c11a90230d861a641ed900d1091032641288ab0d6a21ca02bc0d500da000c11a847d0166015c42182bd056217ec0d240b380e201b405991f101923dea06ac06d000606f44b380cd819a00f47f840cd845a162a064c38706fe046204ac0c9008701c494c82350086218c9d692428087010c11a84f309be203c036807108760352021c071045a4a6411a806d0006161404a80cd0052395c6918ded275a13cc9348cab1f62010c6e684df0ae60b2c51e90d91f36203c22683b4812b01c494c823500da187407b803b13f613cc9348cab0bbe178c26f880f012a0ed486c936502c90336038903d253203340ee8f0b0aa2064c0778326819b01c481e8003046a04dc48a892301660d5c042d081049901b692d880f00e601c462c80ad09d64da4018807125a5010e03892990549010601d836a80533354014803b19ae133c64b8f2d0e7a1b640208f751f4202647908cc6808300e4659803b008200a466b84cf192e3cb439d873500da3292014c029013214cc0208ca50086324c01d8cd7058231cc2518fa1198e033466a8b9b192e0c645af84f9010a07f43684043805214cc9d68363007602640208ca519ae0b041358fa1198d00a62998041199a3ddc66a803b19ae31cc64b84f9010a00a464993ad06c6026c10c8eeb0d2e1bac31e8737226a334c0218293198d010e7e980d9048500a62998cd5199a325c27c8c730082329401d8cd70a8a133c01981f104be3ddc65981ed051600a4516828119920db418d84d9008607a434286830c9a1a9c1ef81b923c500a60208ca50a8a331c0148f67019b0d8c4f3846917e901064cd803b019a331c1af8099047231cc66a8ccd198e335c79086db0cae1b4437583191672325c2df8bcf1f463a3c775912102ee05d486880c50d761ae40d3869d01be08840208c20819b033466a8099199a00dc16c803b192e31cc25180f30a660a04664833d19960efc99284270182086402f823681e7021427c8cd7099e3cb439b86dd01b20cf466540d987260ef41df8cc90ba6040a066ccd519a6026401d8cd7192e31cc63684a3099e2dc2063c1d110f5027603f80f2811b0e5c22b937e80ef251c3a8406f846a26bc001807110c60f5c1f0896925a611f2035c07100d23cdc65a405788fa000c11a884311b6069415a895e808b000c11a8aab07b62aa201ec07126ae1ac2018c597046a0ed45438138805b02142688031146d00ae0a18098804b07648508f40800f141c10e8b32800b00ec11a8a11045e13c400284c7101e05c400384e124563eec037827900ee405c4dd8f6d01b2015c0664007813605c2002c03b0a660004004800d01c20b6400f8f77179e35ac70982ff1bf1000600085a11a9e3ddc681808d000200e40028854800300ec6a780071a06000401284e100563eec327858b099a13d46a68d330b9a2d8a015cd27000e340c01d8d4f04e20094000822f1a9a34cc9d685cd06c63fba012c09d1a16001c6818d27000200b4144802b023631dc0128d430826490a015c02d246e00040028d27000e340c685803d1a3609c4269802b1a92065c63b8223202a351c12382491f8100b60008d27000e340c6858271005a31dc4288d431a66046c6a483671fde17346a6402d8002001469380071a0600f468d820d032e)) (q (ReplayFast.packedGroup 6 0x7144fc88590c3201740b092a50bba00a405187a8838b057405680c310b208ac0e341c381d2057406180ad12ba070c42c81c5038f26e455d82c513d5071611581c3838203a2062c9f9018a2162074c85901d22f244fc80c5815a257494a805d037e01a2061c0c301620f9c00e40c38162017c4fc80730186011c0e1885511ce287c50c8bef018a0712061c3e517ae030a0e2c3df07ca239c5008a19141e449c04b8129142d070e85e846d262e4c3a0dfc02f15f9063e1ef806c828703fc0ca4135831e066c15c8116805f00ec1c5802f0bb6050c1fd805f1ebe04d20ded0cd000904262e885cf021106e61e780ba836f074c18986c70ce23efc80741b5a06602ea066d0cd0175013602680cc82eb01340ba415f809a057a06ac04d01a901de026807680070134001414f809a053a05bc04d016d027e026809e803b013400e41b1809a26ba09ec04d027905560268154835f01347674139809a04e20d5c04d055904d60268134834f013427941a5809a4eb20cfc04d151104b6026812c822f013408b410b809a042a0cdc04d233d04160268104832f013495340f3809a03ca0c9c04d15a9064602689fa81df0134077418f809a227a06cc04d01b106360268b92818301340604187809a23aa0c1c04d139905fe0268a1282fb0134548406b809a01aa0b8c04d122505a6026885a82bb01345114141809a2a8a099c04d1449043e0268888820f013450640fd809a2aaa072c04d144102ee02680ba81bf01340ae40d7950e12ea04dc96702d10136278804c80fb07bc10184cc809b08cc29e807d101e013450881ae809b203c026838300e62a1c00982d880fb28442d4895500fa08bc898904a80fb13b42b990170b2e2e7c2d4842f00fa3154117809a80fb165c312807d00e50136026800d00e613b4292804d0706405c31c91890b320ed41cc8c5501be0f4413f81bb01ad037e292862500e60ed41cc91f70aaa013431c918909da0e0c80b8c550b52166420e80bd01be03941f981ef0591039687f801105b1037e78e9196809b01cc50884ed0a4a037c21785730496405c40783b502e20e6413f804d18aa104c17a40df8c4a01cc01d939503860e640c140d7854e041a04ac2ed0051010e04a8063008502968bf8a6080d332ec01480e50196037c6608c7102fe035c65a8cc30ba228b40528069198a127c235871d0e7644d464a40e5814a00a46628cc3099e037c660817d0ba231c401384991929037e05280d7196a037c01a8cc5101e0cf40148cb918e2035c65a8cc3099e1734780837f01c9037e0658cc501ae32d46618c7101be32e40878cbd1e3e00a206fcc711986071c01440d799860ca406b8c9501fa037c06540fd98e232d417f802881bf266c651922d0051035e0528cc480b7008402d90708117011448883e307ce241c2788912808f00ec04580d714aa14ac02f80470175035e01c808a813b04dc014408b80760ec401d8c0b0b6a16dc04591f7222e017c9d680bb0592037c07b814115fa16ec94680fd0c3a003409980d70aae02e47db809c82674eb457e82a7189204cc04ec5470139022e0c3805f011602ea0c3c03b251a10ba045c03b0115037e01d85e308f201ca066d19f01be227c14d811680ff01fc066418585ba0ba447f418389e209da063c1d7018d001600280ba814b168405240198c0a0062084c10919ed06060e4819a82f7266c180403d87ca0f8401e40cd819a02620bbc3e71f1a4c620baca7d00f10136778804c82df399c21140d5a19a03520b2c1bb06c9057e4d783110d961b2432f86f90e8a267c0379021212e407490f80211362021c22e816d0729057602f80ba82ab12d40354153877601ca04ec3cd0139000e0018a2680ef000c03b414f80061f2203dc00300f502ae00180aa816f000c05b414d800612a20a1c0030b950076001801c8283000c0d8413d80062fea09cc0030eb904de00181cc826b000c5dd412f80061432096c00313ad049600183208247000c443411d8006351208dc0030f29045e00188b88217000c48d410580061022081c003079103ee00187ac81e7000c40140ef8006223a06fc0030be50366001825681ab000c3da40cd80062fb2064c0032411030600187e68177000c11b40b380061e4a058c0030f8902b600187c6812b000c3d7408d80061f3a044c0030fb101e600187d480e3000c3f5406f80061eda036c0030fb501ae00187e080cb000c3dc405780061ef2022c0030f39010e001878a807b000c3ef403180061f8a00ac7dd000701b40218003008a005407b8031046201c411a85a70b324eb49349363007a27ec13e818f16d63154032404580e200548d180ad23e201140184003808600540ee800300e237d2021c205002a01c48f881dd16fa00c40218045a6da13f41da4043840a0cd40188015007a01c48d180b1207a48540218ac10b0e0472021c01503ba022200ac04300620034277822d0062169c00a806d046a01cc1da83bb09060e7c03c4043806201c411a810b0085005630e8045006200f402b85a1251a155c00a82d880af01c40188231007a0b242c39299046a0a9c02b83b12759015e2d08030808b015c018404380da010c00182352561010e562823114f201c48f8891900620aa403891f1007a011411680430e1201ac212803104620b248c38b3280d708c403891f114e200f402280431402) (ReplayFast.packedGroup 6 0xcfc1a691f515190016021806d002a011c010809f07ce076454e90e90e461c4c81d838f252e1bd420391f5000a2a32010c09f008601b400a802313060f9c0398031152e11d4635802700420b7c32c8a8d0dea020c80e4031808e2a74021806d00621ca432e8021802a010c010802680630f9c83e890c804f271453c402180460054635804300da0f9c4c180c3151a02a484f8866802b011c54e8021152e01b400a8043031a008c01e8a710042207c25287290cba260c013817100d60e3c01891ed121501ae2d784430342427c410403194e212940b88f93079e2352013c043031a008c01e8a710042207c25287230e2640ec18e806d002a1ca432e87250cf21c9c3388983013e219c3bb805d0b12427c77d81a3029605e40138ab4802b010c0c68023007a29c4010881f094a1c8c3898117011601ac1f38031012e0052035c023022e00f40458043031a29c4010881f094a1c8c38980fd012e050201ec043007a01b41f3809e807b00f40b9802100860634011898300d600c400a811d09421c8c389807300f2020e1c79251001500161e7800480f316bc1b1903903320112035ca9d0042010c686898300d6010c98c87290e8a020c01e836302e6008403c80870146002c51b8000810f4c64394865d213e221203cc043031a00f402189830b5e07641b18173008901ae01e836302e60084021818d130601ac07e8141032e0764043403d80f2008c01e81730042010c4c18089032e047498c80610e4e1ca40bb86e70cba1d14051837b014e1e7c29a408980f2008c01e81730042010c0c6898309421c9c39486e70cba1d140448141154a00540418061014e05dc1bd80a313090226021811b004600f403c81730112008c01e8000814f018406740898086063425087290cba1c9c3738983011201ac07e80610b5e3d04069817d01420684053844303060e3c29783d3067e0de2044c043031a260c03692750a26145c25087290e8a078c39386e700c205dc1bd81a10146110c8418f19226501e6011803d02e60084021818d130601e40638ac920a229ec043c5af0089020e2828534808b002c0008127146e020c04384428043010c011802101f202ea01cc03900b5008605d80e9130601740218021031a008c0558106804302ec056802101d2010c4c1804500ba2084445810f10fe118c8f640458046045c021806b008a040c04485172329008607480430046260c01080f9824601ac039903301f100860b98021087a063402e810f0202041e056887e8203076428b83c320da05b475440e98086063408091b3017603a4056817c81d3010c07481010176041c0c691b303b24c640bb8727034619c40398475206621fc0a1814a820f06348d980ad1215040605d806b0086008c0399033024603e608b901b011103a6039804301d200c479f87290e8a01ac01180bb2066045c0448517272103a6011804301d2045c0da810a81d3010c002818d00e646cc8198a8c810b0e0406640438046007201ec175007a0552011c023010a260c021807900ba21ea021c98300c2010a011c03b010a2bf4074809f008e01b454e83e5004503a60428a7881cb145c77e4085810a027a04bd03b071e06e2042c06d130601cc433805d01d242f404b80e5008e10e49a68111121a2a5454b81a9035a04a407c808503820e1408c40f980b603ac2c4866f030102163fb8085145200a2074ca8d031e01b454680731306002c19480e50c2202fc1c783b481cb011c54e40c5a71614b428040c3869a06f2058c3e70c2e127415481250eca1b2c22d86f90bc6480425983b9072e0e3c80e8b0520ba24ba056d03300e5025607c82c100b5024e1768f8e80a307840b1917f05aa0b6c298908b0bfa17fc57685f9045201447788b2904f205ba02dc0e9012a02b408380730d96197c05880e5018621540eb84390b7a016c0d180d3027604fc6d9405ba70a02b40838073012a4c5c22d86270872085c05880e501861b2c360865f0d86186442a80c503ae0bdc023809311da1dbc3b888e900b60e4481c80a701520e3c46883cf11c9016e0eb81a102b2056c095805b01a5024e0568073012a189c21c82171432041c36180b103ae0bdc02381570722029c0548a1f01260404507410781ca18640588855018a0c1c023930921ee233a072c13301ca041a099c047026603140c382ed0c2a4c2405840e5812a02b40628187008e04cc09c80e508da4c5a09cc6cb0cf60bb423081af225103160568bd7012b256c50580b103ae0c1c0568047012a0af431381690c32031406190bd2062217442b80051036040684a8522818b05a4058884f16aa214a04ac095029a027c05881d7060e030c30c800502a22eba04ac0b1060e02b40a7813900c22bf40628619269647e404a8853261a10940db40c58162011c099931102fd02560588061008e18649a591f9142a025447240ad8162037c11589f9013e040406180ad12b6011c3f7885500ba00940628a0e8203027c0568f8b0e5e1b3411589f926964164023814902ba49f2048c03b222d009e28185051f161c943a086790e461c4c37a91eb23d216bc94b903b004e04040488fab227a150c3a686dd0dfa130c3178f2707ea0d148fa415d8552434c155817b1cce3df40d2924281d3017c4fc40c5941640cc3fe40ad80be02b415480c4815b2574056815d0186070c005812701d2))) (q (q (ReplayFast.packedGroup 6 0x1401c85a916ae0024008801f22360114136800300663132022c5a90b42002c1b18ad301a22f542688331030a027c36b8015008a1c3c05884308087010c06f40198032016a022c25f00fd010612f83f8807f080406f403782ce016a01ac0df15da016a019c25f150100c605e80de805f14a406f402ba18e016a012c0b501bd008e0f7805a8043097c5dc401d807a004a00ac02b0051004e02f80130c4e00548188072802b232c0238005002601bc03989b10176189c00e8439042e008400a81b10e0e024a010c1b107be00544cf401d808e004c03989b10176001403b90bd002b0f3c1c785231355004e023883f00260074002801505720acc02d806f000a06c44879059118600644b8905d11810066122909103660b5200ac00503a606c495486cb0e5600540374013800a011c41f81b10032004c03288a911e200849a586c70d5a0c948698167047209142ff81ef025a25b40f9828c8043058c84092170552009423e4013800a20fc0108105000e452400982b900b5004e01081050026059c05d81ef027a010a009c047003203ec002883f132e452415482b901ce016c2c380bb15da080400940218032011c0d88023227626c40378bc1004245fc5334023800a03bc0119148802706c40f78c37206a023c1cf838f095e26844d3801312e900968ab807d053d00660d88019135a0f9c03740238552000200cc019106e00640b98047107e44ec011898f085a0072011c1b1000a074c81286c90e8a030c01189b501ca268a011c1b103a618640af806f004a267a00cc83f000a0ae402d8019028a051c89d80990052044c08a807500962bf200cc0052546007200bcafd112a01c44c8805d057a01a200ac90f1f15004e1709058801b0f9c24d4001805e002c009838d001a002c00081528027003401d83811ebe004c00b8f75006601cc08980150f4e124200bc99b0019005602f803b07023d7c00a8013017600340059335235e01cc02986770775004e01d83811ebe017c00684ef006602ec00b85870402004a00bc03301763bc42a6812d174e4a0409840138b0e0162006c073001a00bc01d805f012a004c0488f5f03de02ec277800b071a0ed400b858526520d544bd8019271609741d08c36803307bc2ae824f00aa04b200bcf65174e098c12787a68027017c05d803b012a00340058381087210dc2d28597219a0ed4200859d2716092400b400d8076002c00c8381087216942cb807303e20eec1da80950026116c2ce805f008e4e2c00280bb0ab643349b68ab9009a003200cc073005e016c01d800b071a07c41da805f008e00441c7800500620d8402093950c1e00641d68035056e4a2200cc00500b602dc079813500460bac00c403181760e3404a805b23b61534129894f01d600a400dce51003300c472b400d91f60072005c03b101e003402f838706fe445c7af800b01be433486982d705b645fc00d81a9036605ac114811126c23db47e98335098a094400bc96b01b224a2005c05f101e0dfc066910b101e003402f838706fe006c00580bb001a203c1c3911726a643cc2c09331018a14a41d98019200e0252005c0d9024600140238329001606c401b83ad007e005c02b89a7136a21b428b8b2d233a2c5a01bc1b10c3202cc41e8841108a28d4805905d02bd00d60d880b3017e20f200dc00d101e0e1c88b805f000a011c1bf910b065202840d681110176006c01b81f102ca03141c7803500160eb40d88619015e20f201ac0d501e6066c19e810c8037203c1c3800d00be06b4088837f03764d8405d80b9016a445c02384ef065200d47f28bf101e20bd425d81f1018a4cd419e80670966006c58b803f10de064c23e401b9c863a8c7718ee1245a385200bc00b036200fc06d89a7231e015a00ac01b0175003e0238ac8800316a402f800f0872005c270819d070200ec51683631eea109405d8015010a0894295857306ee120c0b9811503160624333863500920204000819b057a035200bc00f08720114007843913363dd43bc8033007628b421280ff099214ac21b805f01760054042804f03164cd43488667002e04849b6889d033e026a027d26b2502035c2444045806603b4022400181c2152c0004045801e3dd4295843700be16942cb938b1f8e02ec2948459266a120a007c00f00be02ec2d28bbd034e010c20284df03764362021cbbd034a08a2007c5a90086017c05d90cd095612b47ba8051001e218c2c3804f04020112027c05100be003c40780430176433493580611fd5003e007804e80c306444c04051901e010c02f80bb219a003c5fa819100a249ac957805f008e0294243405180be02ec0238f7508e201440d5404f826e01a2022c113022a11ec23880dd0c862e5a021c435087243fc46b8053009e078433b9326807b018403180b28063348c05d8219258e37b2013cf470009001e04f80070191008e02d80f7000a01a401482b7057203d2003c005084a12740038afd026e011c903802108b6008c03480270592065401482830211009e161805b05d600a2011c2a912d60654585899b084100861f380050eca416415480eb12d60b849228977057a21d2002c98300860054023818d00da008404f8a9d08ba16bc002802707ce07641b18044800b010c0368015008e008404f83e703b22a7487487230e261bd4212929707d6001454a916d004e) (ReplayFast.packedGroup 3 0xc00080071f32218c2c3803f0056009402140078016000c000805f013e004c002807b10c60af400b8019001221c4003800c8017002c02f80e28017000400580350085002e009805f037e00f40058028802b0784192899b1fe90046438805d0119002e0028013057a011c416801925a1002604f8005002601ec15e905d1045000e000805f03823ddc01c8043008e0a54010809c8003000402f81c11eee002c1b1803301ee00e45ab8295223600442d484ef0012000c01790111899002601c85a916ae007c00980090b420aa400581f304da047c1078ad301a21a3426883310d921b5c013870f0862253c00a40338016)) (q (ReplayFast.packedGroup 2 0x348c72b8ded1c9613a401680ca801306fc001800700d20074000804700be2b2400280090036007400982ed05c204bc00a80108013017c0028001037e000c0038069003a011c5648023002e00ec5de81a5008621bc018812d006a116c06080370e2d001e000800b000e017c41c40078002002c00780230016) (ReplayFast.packedGroup 1 0xdf8003000e01a4000801d008e0024564800517920102002cb65037e01a400282f705d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26665 : (runProg 6 (evenMask 217) (s26665,get4 s26665 0) p26665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h42 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,(R (R Z5544 u42 42) u106 106),Z960,Z960⟩,⟨(R Z2133 u106 106),(R Z6496 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3255 127),(R (R Z7446 u85 85) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z194,(R (R (R Z5005 u42 42) u76 76) u106 106),Z194,Z194⟩,⟨(R u82 Z1329 82),Z5716,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z2396 u106 106),Z6735,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3462,(R Z7687 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z460,Z5134,Z460,Z460⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5819 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6891 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3701⟩,⟨⟨Z692,(R Z5260 u84 84),Z692,Z692⟩,⟨(R u116 Z1852 116),Z6108,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7105 u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R (R Z4661 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4910 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1154 u24 24),Z5578,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2240,Z6551,Z2240,Z2240⟩,⟨(R u127 Z3293 127),Z7577,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z300,(R (R Z5025 u38 38) u76 76),Z300,Z300⟩,⟨Z1389,Z5740,Z1389,Z1389⟩,⟨Z2475,(R Z6792 u85 85),Z2475,Z2475⟩,⟨Z3557,(R (R Z7717 u94 94) u104 104),Z3557,Z3557⟩⟩,⟨⟨Z512,Z5154,Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5849 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2834 127),(R Z6970 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩,⟨⟨(R u15 Z732 15),(R Z5287 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1907,Z6168,Z1907,Z1907⟩,⟨(R u124 (R u116 Z3112 116) 124),Z7129,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,Z4760⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4933 u76 76) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1259,Z5613,Z1259,Z1259⟩,⟨Z2318,(R Z6632 u104 104),Z2318,Z2318⟩,⟨Z3351,Z7618,Z3351,Z3351⟩⟩,⟨⟨Z353,(R Z5060 u84 84),Z353,Z353⟩,⟨Z1421,(R (R Z5768 u42 42) u106 106),Z1421,Z1421⟩,⟨(R u49 Z2518 49),Z6825,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3613,(R Z7777 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z579,Z5179,Z579,Z579⟩,⟨Z1770,Z5992,Z1770,Z1770⟩,⟨Z2912,(R Z7000 u70 70),Z2912,Z2912⟩,Z3823⟩,⟨⟨(R u79 Z754 79),(R Z5445 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1998,(R Z6312 u85 85),Z1998,Z1998⟩,⟨(R u127 Z3164 127),(R Z7168 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4816⟩⟩,⟨⟨⟨Z160,(R Z4980 u76 76),Z160,Z160⟩,⟨Z1289,Z5671,Z1289,Z1289⟩,⟨Z2358,Z6676,Z2358,Z2358⟩,⟨Z3399,Z7647,Z3399,Z3399⟩⟩,⟨⟨(R u1 Z414 1),Z5104,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1504,(R (R (R Z5796 u38 38) u42 42) u106 106),Z1504,Z1504⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6847,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3645,(R Z7844 u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z646 79),(R Z5235 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,(R Z6056 u70 70),Z1817,Z1817⟩,⟨Z2965,(R Z7069 u85 85),Z2965,Z2965⟩,Z3875⟩,⟨⟨(R u79 Z788 79),(R (R Z5491 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2047,Z6432,Z2047,Z2047⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7382 u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,Z4856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4885 u42 42) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5550,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2205,(R (R Z6507 u94 94) u104 104),Z2205,Z2205⟩,⟨(R u127 Z3259 127),(R (R Z7454 u85 85) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z5009 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R Z5722 u38 38),Z1341,Z1341⟩,⟨(R Z2400 u106 106),(R Z6741 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3508,(R Z7693 u94 94),Z3508,Z3508⟩⟩,⟨⟨(R Z481 u42 42),(R Z5139 u38 38),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1618,Z5828,Z1618,Z1618⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6900 u70 70),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3721⟩,⟨⟨Z704,(R Z5267 u84 84),Z704,Z704⟩,⟨(R u116 Z1860 116),(R Z6126 u94 94),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u127 Z3056 127),Z7109,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4915 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1181 u85 85),(R Z5589 u38 38),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2249,(R Z6564 u118 118),Z2249,Z2249⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7586 u94 94) u118 118),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z5033 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,Z5749,Z1394,Z1394⟩,⟨Z2479,(R Z6811 u104 104),Z2479,Z2479⟩,⟨Z3566,(R Z7729 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z519 15),(R Z5160 u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨(R u127 Z2847 127),(R Z6977 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3761⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1917,Z6246,Z1917,Z1917⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z7138 u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,Z4767⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4963 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1265,(R (R Z5634 u42 42) u106 106),Z1265,Z1265⟩,⟨Z2329,(R Z6640 u104 104),Z2329,Z2329⟩,⟨Z3357,(R Z7632 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z364,(R Z5065 u84 84),Z364,Z364⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5773 u42 42) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),(R Z6830 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3617,(R Z7798 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z586,Z5189,Z586,Z586⟩,⟨Z1788,Z6011,Z1788,Z1788⟩,⟨(R u49 Z2930 49),(R (R Z7017 u70 70) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3831⟩,⟨⟨(R u15 Z759 15),Z5458,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2016,(R Z6336 u85 85),Z2016,Z2016⟩,⟨Z3177,(R Z7325 u104 104),Z3177,Z3177⟩,Z4823⟩⟩,⟨⟨⟨Z164,(R Z4987 u76 76),Z164,Z164⟩,⟨Z1295,(R (R Z5687 u42 42) u106 106),Z1295,Z1295⟩,⟨(R Z2372 u38 38),Z6700,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3418,Z7655,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z426 1),Z5110,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1512,(R (R (R Z5801 u38 38) u42 42) u106 106),Z1512,Z1512⟩,⟨(R u113 Z2635 113),(R Z6863 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩,⟨⟨(R u79 Z657 79),(R Z5239 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,(R Z6064 u70 70),Z1822,Z1822⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z7074 u85 85),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5514 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2056 u38 38),(R Z6449 u94 94),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u63 Z3233 63),(R Z7418 u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4861 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4893,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z995 u24 24) u52 52),Z5562,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2219,(R Z6520 u94 94),Z2219,Z2219⟩,⟨(R u63 Z3266 63),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z249,(R (R (R Z5014 u42 42) u76 76) u106 106),Z249,Z249⟩,⟨Z1369,Z5729,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6767,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3517,(R (R Z7698 u94 94) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z485 u42 42),Z5144,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1630 u24 24),(R (R Z5838 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2806,(R (R (R Z6939 u70 70) u85 85) u104 104),Z2806,Z2806⟩,Z3730⟩,⟨⟨(R Z720 u94 94),(R Z5273 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1893 u38 38),Z6136,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3063 127),Z7117,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4923 u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5599 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6576 u104 104),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3318,(R Z7595 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5038 u42 42) u76 76) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1399,(R Z5755 u38 38),Z1399,Z1399⟩,⟨(R Z2502 u104 104),Z6817,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3587,(R Z7739 u118 118),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z551 79),Z5166,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1736 u42 42),(R Z5972 u85 85),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2855,(R (R Z6982 u70 70) u94 94),Z2855,Z2855⟩,Z3765⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,(R Z6268 u104 104),Z1923,Z1923⟩,⟨(R u63 Z3128 63),(R Z7152 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4774 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4970 u38 38) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1273,Z5640,Z1273,Z1273⟩,⟨Z2340,(R Z6650 u104 104),Z2340,Z2340⟩,⟨Z3375,(R (R Z7636 u94 94) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z377 u24 24),Z5088,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1471,Z5783,Z1471,Z1471⟩,⟨(R u49 Z2547 49),(R Z6834 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3632,(R (R Z7821 u104 104) u118 118),Z3632,Z3632⟩⟩,⟨⟨Z590,(R (R (R Z5215 u42 42) u84 84) u106 106),Z590,Z590⟩,⟨Z1798,(R Z6024 u118 118),Z1798,Z1798⟩,⟨(R u113 Z2946 113),(R Z7022 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩,⟨⟨(R u15 Z763 15),(R (R Z5466 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2028 u104 104),(R Z6408 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3197,(R Z7343 u94 94),Z3197,Z3197⟩,(R Z4840 u38 38)⟩⟩,⟨⟨⟨Z174,(R Z4992 u76 76),Z174,Z174⟩,⟨Z1304,Z5704,Z1304,Z1304⟩,⟨Z2378,(R Z6719 u70 70),Z2378,Z2378⟩,⟨Z3434,(R Z7668 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z441 65),Z5116,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1521 u22 22),(R Z5807 u38 38),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u124 (R u116 Z2690 116) 124),Z6873,(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,Z3668⟩,⟨⟨Z669,(R Z5246 u84 84),Z669,Z669⟩,⟨Z1829,(R Z6080 u70 70),Z1829,Z1829⟩,⟨(R u124 Z2995 124),(R (R Z7080 u85 85) u118 118),(R u124 Z2995 124),(R u124 Z2995 124)⟩,Z4135⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114),(R (R Z5525 u42 42) u106 106),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u114 114)⟩,⟨(R Z2104 u42 42),Z6456,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3247 63),(R (R Z7427 u85 85) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4868 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4904 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z5567 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2235,Z6536,Z2235,Z2235⟩,⟨(R u63 Z3273 63),(R (R Z7488 u85 85) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5020 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1381,(R (R Z5734 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6783 u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3536,(R (R Z7712 u94 94) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5150 u42 42) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5843 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6961 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩,⟨⟨(R u15 Z726 15),(R (R Z5281 u38 38) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1900,Z6150,Z1900,Z1900⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7123 u94 94),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4927 u76 76) u84 84),Z88,Z88⟩,⟨Z1235,Z5605,Z1235,Z1235⟩,⟨(R u124 Z2285 124),Z6588,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3324,(R Z7612 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z343 79),(R Z5051 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1406,(R (R Z5761 u42 42) u106 106),Z1406,Z1406⟩,⟨(R u49 Z2509 49),Z6821,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3594,(R Z7757 u118 118),Z3594,Z3594⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5173 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1760 u106 106),(R Z5985 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R (R Z6990 u70 70) u94 94) u118 118),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3813⟩,⟨⟨(R u79 Z750 79),Z5427,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6300 u85 85),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z3153 127),(R Z7157 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4780 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4975 u76 76),Z141,Z141⟩,⟨(R Z1285 u81 81),(R (R Z5656 u42 42) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2347,Z6656,Z2347,Z2347⟩,⟨Z3392,(R Z7642 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z5095 u42 42) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1496 u94 94),(R Z5790 u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2610 49),Z6839,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3639,(R Z7826 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z5226 u38 38) u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1812,(R Z6032 u70 70),Z1812,Z1812⟩,⟨(R u113 Z2955 113),(R Z7030 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3861⟩,⟨⟨(R u15 Z767 15),(R (R Z5481 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2037,(R Z6423 u104 104),Z2037,Z2037⟩,⟨Z3209,(R Z7360 u118 118),Z3209,Z3209⟩,Z4851⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5001 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u82 Z1322 82),(R (R Z5710 u42 42) u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2388,(R Z6727 u70 70),Z2388,Z2388⟩,⟨Z3452,(R Z7680 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z450 65),Z5127,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5813 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6886 u70 70) u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3686⟩,⟨⟨Z688,(R Z5254 u84 84),Z688,Z688⟩,⟨(R Z1843 u52 52),(R (R Z6094 u70 70) u118 118),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3018,Z7097,Z3018,Z3018⟩,(R (R (R Z4596 u38 38) u42 42) u106 106)⟩,⟨⟨Z925,(R (R Z5535 u42 42) u106 106),Z925,Z925⟩,⟨Z2122,(R Z6486 u118 118),Z2122,Z2122⟩,⟨(R u127 Z3251 127),(R (R (R Z7437 u85 85) u94 94) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4873 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z963,Z5546,Z963,Z963⟩,⟨(R Z2134 u106 106),(R Z6500 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3256 127),(R Z7448 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z5006 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1330,(R Z5717 u38 38),Z1330,Z1330⟩,⟨(R Z2397 u106 106),Z6736,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3463,(R Z7688 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z470,Z5135,Z470,Z470⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5820 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2755,(R (R Z6894 u70 70) u104 104),Z2755,Z2755⟩,Z3703⟩,⟨⟨Z694,(R (R (R Z5261 u42 42) u84 84) u106 106),Z694,Z694⟩,⟨Z1853,(R Z6112 u85 85),Z1853,Z1853⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7106,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R (R Z4663 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4911 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1161 88),Z5581,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2241,Z6552,Z2241,Z2241⟩,⟨(R u127 Z3294 127),(R Z7578 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z5026 u38 38) u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1390,Z5744,Z1390,Z1390⟩,⟨Z2476,Z6806,Z2476,Z2476⟩,⟨Z3559,(R Z7723 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z513 15),Z5156,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5851 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),(R (R Z6971 u70 70) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩,⟨⟨(R u15 Z735 15),(R Z5288 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,(R Z6234 u85 85),Z1911,Z1911⟩,⟨(R u124 Z3113 124),(R Z7130 u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R (R Z4761 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4934 u76 76) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1260,(R (R (R Z5618 u38 38) u42 42) u106 106),Z1260,Z1260⟩,⟨Z2319,(R Z6635 u104 104),Z2319,Z2319⟩,⟨Z3352,Z7623,Z3352,Z3352⟩⟩,⟨⟨Z354,(R Z5061 u84 84),Z354,Z354⟩,⟨(R u124 Z1424 124),(R (R Z5769 u42 42) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2524 49),(R Z6827 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,(R (R Z7780 u104 104) u118 118),Z3614,Z3614⟩⟩,⟨⟨Z580,Z5180,Z580,Z580⟩,⟨Z1782,Z5995,Z1782,Z1782⟩,⟨(R u49 Z2920 49),(R (R Z7002 u70 70) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3826⟩,⟨⟨(R u79 Z755 79),(R (R Z5447 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2001,(R (R Z6323 u85 85) u104 104),Z2001,Z2001⟩,⟨(R u127 Z3165 127),(R Z7172 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4818⟩⟩,⟨⟨⟨Z161,(R Z4981 u76 76),Z161,Z161⟩,⟨Z1291,(R (R (R Z5673 u38 38) u42 42) u106 106),Z1291,Z1291⟩,⟨Z2364,(R Z6682 u118 118),Z2364,Z2364⟩,⟨Z3412,(R Z7650 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z415 1),Z5105,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1506,(R (R (R Z5797 u38 38) u42 42) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2632 113),(R Z6849 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3647,Z7845,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z647 79),(R Z5236 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1818,(R (R Z6058 u70 70) u94 94),Z1818,Z1818⟩,⟨Z2972,(R Z7070 u85 85),Z2972,Z2972⟩,Z3879⟩,⟨⟨(R u79 Z793 79),(R (R Z5493 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2048,Z6436,Z2048,Z2048⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7397 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4886 u42 42) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R Z5552 u38 38) u42 42) u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2214,(R Z6512 u94 94),Z2214,Z2214⟩,⟨(R u127 Z3261 127),(R (R Z7461 u85 85) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5011 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z5724 u38 38),Z1343,Z1343⟩,⟨Z2401,Z6744,Z2401,Z2401⟩,⟨Z3510,(R (R Z7695 u94 94) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R Z482 u42 42),Z5140,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1619,Z5832,Z1619,Z1619⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6925 u70 70) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3724⟩,⟨⟨Z710,(R (R Z5268 u38 38) u84 84),Z710,Z710⟩,⟨(R u116 Z1864 116),(R Z6128 u94 94),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u127 Z3057 127),(R Z7111 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4917 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5591 u42 42) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2251,Z6566,Z2251,Z2251⟩,⟨(R u127 Z3298 127),(R Z7587 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5035 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1395,Z5751,Z1395,Z1395⟩,⟨Z2492,Z6812,Z2492,Z2492⟩,⟨Z3572,(R (R Z7732 u94 94) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z530 15),(R Z5161 u38 38),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5870,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u127 Z2849 127),(R Z6978 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3762⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5293 u42 42) u84 84) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1918,(R Z6250 u94 94),Z1918,Z1918⟩,⟨(R u124 Z3120 124),(R Z7143 u118 118),(R u124 Z3120 124),(R u124 Z3120 124)⟩,(R Z4770 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4966 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1267,(R (R Z5635 u42 42) u106 106),Z1267,Z1267⟩,⟨Z2330,(R (R Z6645 u104 104) u118 118),Z2330,Z2330⟩,⟨Z3359,(R Z7633 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z366,(R (R (R Z5066 u42 42) u84 84) u106 106),Z366,Z366⟩,⟨Z1447,Z5775,Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z6831 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3618,(R (R Z7801 u104 104) u118 118),Z3618,Z3618⟩⟩,⟨⟨Z587,Z5191,Z587,Z587⟩,⟨Z1789,Z6012,Z1789,Z1789⟩,⟨(R u49 Z2932 49),(R (R Z7018 u70 70) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3832⟩,⟨⟨(R u15 Z760 15),Z5460,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),(R Z6348 u85 85),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3194,Z7331,Z3194,Z3194⟩,(R (R Z4831 u42 42) u106 106)⟩⟩,⟨⟨⟨Z165,(R Z4988 u76 76),Z165,Z165⟩,⟨Z1298,(R (R Z5689 u42 42) u106 106),Z1298,Z1298⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6712 u118 118),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3420,Z7659,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z434 65),Z5112,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1513,(R Z5802 u38 38),Z1513,Z1513⟩,⟨(R u113 Z2636 113),(R Z6864 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3663⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1823,(R Z6068 u70 70),Z1823,Z1823⟩,⟨(R Z2990 u42 42),(R (R Z7075 u85 85) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5517,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R Z6450 u94 94),Z2083,Z2083⟩,⟨(R u63 Z3234 63),(R Z7422 u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4898,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z996 u18 18) u24 24) u52 52),Z5563,(R (R (R Z996 u18 18) u24 24) u52 52),(R (R (R Z996 u18 18) u24 24) u52 52)⟩,⟨Z2224,(R Z6530 u94 94),Z2224,Z2224⟩,⟨(R u63 Z3267 63),(R (R Z7473 u85 85) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z258,(R Z5016 u76 76),Z258,Z258⟩,⟨Z1370,Z5731,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6768 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3521,(R Z7700 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z491,Z5145,Z491,Z491⟩,⟨(R Z1631 u24 24),(R (R Z5839 u42 42) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2808 63),(R (R Z6941 u70 70) u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3733⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5274 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1894 u38 38),(R Z6143 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z7118 u94 94),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,(R (R (R Z4744 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4924 u76 76) u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5600,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2273,Z6580,Z2273,Z2273⟩,⟨Z3319,Z7596,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1400,(R Z5756 u38 38),Z1400,Z1400⟩,⟨Z2503,(R Z6818 u94 94),Z2503,Z2503⟩,⟨Z3589,(R Z7749 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z555 79),Z5168,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5980,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2859,(R (R (R Z6985 u70 70) u94 94) u104 104),Z2859,Z2859⟩,Z3773⟩,⟨⟨(R u79 Z747 79),(R Z5307 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1955,Z6276,Z1955,Z1955⟩,⟨(R u63 Z3140 63),(R Z7153 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4775 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4971 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1274,Z5653,Z1274,Z1274⟩,⟨Z2341,(R Z6651 u104 104),Z2341,Z2341⟩,⟨Z3376,(R Z7638 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R Z378 u24 24),Z5090,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1492,Z5785,Z1492,Z1492⟩,⟨(R u49 Z2549 49),(R Z6835 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3633,(R Z7822 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z591,(R Z5222 u84 84),Z591,Z591⟩,⟨Z1799,Z6026,Z1799,Z1799⟩,⟨(R u113 Z2947 113),(R (R Z7025 u70 70) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩,⟨⟨(R u15 Z764 15),Z5469,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2029,Z6410,Z2029,Z2029⟩,⟨Z3199,(R (R Z7346 u94 94) u104 104),Z3199,Z3199⟩,(R (R Z4842 u42 42) u106 106)⟩⟩,⟨⟨⟨Z180,(R Z4994 u76 76),Z180,Z180⟩,⟨Z1307,Z5706,Z1307,Z1307⟩,⟨Z2382,(R (R Z6720 u70 70) u94 94),Z2382,Z2382⟩,⟨Z3436,(R (R Z7671 u104 104) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u65 Z446 65),(R Z5118 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1525 u22 22),(R Z5808 u38 38),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u116 (R (R Z2696 u84 84) u114 114) 116),(R Z6876 u118 118),(R u116 (R (R Z2696 u84 84) u114 114) 116),(R u116 (R (R Z2696 u84 84) u114 114) 116)⟩,Z3670⟩,⟨⟨Z671,(R Z5247 u84 84),Z671,Z671⟩,⟨Z1831,(R Z6082 u70 70),Z1831,Z1831⟩,⟨Z2998,(R Z7081 u85 85),Z2998,Z2998⟩,(R (R Z4341 u42 42) u106 106)⟩,⟨⟨Z917,Z5531,Z917,Z917⟩,⟨(R Z2105 u42 42),(R Z6466 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3248 127),(R Z7429 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R (R Z4869 u38 38) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4907 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,(R (R Z5568 u42 42) u106 106),Z1141,Z1141⟩,⟨Z2236,(R Z6543 u104 104),Z2236,Z2236⟩,⟨(R u63 Z3274 63),(R Z7567 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5021 u38 38) u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1382,(R (R Z5735 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6786 u85 85) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3539,(R (R Z7713 u94 94) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5151,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5844 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2823 63),(R (R Z6964 u70 70) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3745⟩,⟨⟨(R u15 Z727 15),(R (R Z5282 u38 38) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1901,Z6152,Z1901,Z1901⟩,⟨(R u124 (R u116 Z3108 116) 124),(R (R Z7126 u94 94) u118 118),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,Z4756⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1236,Z5607,Z1236,Z1236⟩,⟨(R (R Z2290 u76 76) u106 106),Z6600,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3325,(R Z7613 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z344 79),(R Z5053 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1408,Z5764,Z1408,Z1408⟩,⟨(R u49 Z2510 49),(R Z6822 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3595,(R Z7761 u118 118),Z3595,Z3595⟩⟩,⟨⟨Z567,(R (R Z5174 u42 42) u106 106),Z567,Z567⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5986 u94 94),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z6991 u70 70) u94 94),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3814⟩,⟨⟨(R u79 Z751 79),Z5431,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6302 u85 85),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3154 127),Z7163,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4781 u84 84)⟩⟩,⟨⟨⟨Z146,(R Z4976 u76 76),Z146,Z146⟩,⟨(R Z1286 u81 81),Z5659,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2348,Z6660,Z2348,Z2348⟩,⟨Z3394,Z7643,Z3394,Z3394⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5096,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5791 u38 38),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6841 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3641,(R (R Z7828 u104 104) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1813,(R Z6038 u70 70),Z1813,Z1813⟩,⟨(R u113 Z2956 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩,⟨⟨(R u15 Z768 15),(R (R Z5488 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2038,(R Z6424 u104 104),Z2038,Z2038⟩,⟨Z3215,(R Z7363 u104 104),Z3215,Z3215⟩,(R (R Z4852 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5002 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u82 Z1323 82),Z5712,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2389,(R (R Z6729 u70 70) u118 118),Z2389,Z2389⟩,⟨Z3456,Z7681,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z452 65),Z5128,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5815 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6888 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3691⟩,⟨⟨Z689,(R Z5257 u84 84),Z689,Z689⟩,⟨(R Z1844 u52 52),(R Z6098 u70 70),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u63 Z3035 63),Z7099,(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4657 u42 42) u106 106)⟩,⟨⟨Z936,Z5541,Z936,Z936⟩,⟨Z2125,Z6490,Z2125,Z2125⟩,⟨(R u127 Z3252 127),(R (R Z7439 u85 85) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4875 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4883 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5547,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2135,(R (R Z6505 u94 94) u104 104),Z2135,Z2135⟩,⟨(R u127 Z3257 127),(R (R Z7451 u85 85) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z5007 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 Z1334 82),(R (R (R Z5718 u38 38) u42 42) u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2398,(R Z6737 u94 94),Z2398,Z2398⟩,⟨Z3465,(R (R Z7690 u94 94) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z471,Z5137,Z471,Z471⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5822 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2764,(R Z6896 u70 70),Z2764,Z2764⟩,Z3704⟩,⟨⟨Z695,(R Z5264 u84 84),Z695,Z695⟩,⟨(R u116 Z1854 116),Z6120,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7107 u94 94),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4680⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4913 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1162 88),Z5585,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2242,Z6556,Z2242,Z2242⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7581 u94 94) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1392,Z5746,Z1392,Z1392⟩,⟨Z2477,(R Z6807 u94 94),Z2477,Z2477⟩,⟨Z3560,(R (R Z7725 u94 94) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5158 u38 38) u42 42) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5853,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),(R Z6972 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩,⟨⟨(R u15 Z736 15),(R Z5289 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1912,Z6242,Z1912,Z1912⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z7135 u118 118),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,Z4764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4936 u76 76) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1262,(R (R Z5632 u42 42) u106 106),Z1262,Z1262⟩,⟨Z2326,(R Z6636 u104 104),Z2326,Z2326⟩,⟨Z3353,(R Z7625 u118 118),Z3353,Z3353⟩⟩,⟨⟨Z357,(R Z5062 u84 84),Z357,Z357⟩,⟨(R u124 Z1427 124),(R (R Z5770 u42 42) u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2530 113),Z6828,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3615,(R Z7781 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z581,Z5183,Z581,Z581⟩,⟨Z1785,(R Z6003 u104 104),Z1785,Z1785⟩,⟨(R u49 Z2921 49),(R Z7011 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩,⟨⟨(R u79 Z757 79),Z5454,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2002,(R Z6328 u85 85),Z2002,Z2002⟩,⟨(R u127 Z3166 127),(R (R Z7300 u85 85) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4819 u42 42) u106 106)⟩⟩,⟨⟨⟨Z162,(R Z4983 u76 76),Z162,Z162⟩,⟨Z1292,(R Z5676 u38 38),Z1292,Z1292⟩,⟨(R (R Z2369 u38 38) u42 42),Z6686,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3413,Z7651,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z420 1),Z5107,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1507,(R (R (R Z5798 u38 38) u42 42) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2633 113),Z6851,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3649,(R Z7848 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z648 79),(R Z5237 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1819,(R (R Z6060 u70 70) u94 94),Z1819,Z1819⟩,⟨(R Z2987 u60 60),(R (R Z7071 u85 85) u94 94),(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z3880⟩,⟨⟨(R u79 Z794 79),Z5509,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2049,(R Z6444 u118 118),Z2049,Z2049⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7413 u85 85),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,(R Z4859 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4888 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,(R Z5556 u38 38),Z978,Z978⟩,⟨Z2217,(R Z6514 u94 94),Z2217,Z2217⟩,⟨(R u127 Z3263 127),(R (R Z7469 u85 85) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5012 u38 38) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1362,(R (R Z5725 u42 42) u106 106),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6746 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3512,(R Z7696 u94 94),Z3512,Z3512⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z5141 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1627 u24 24),Z5834,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6934 u70 70) u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3725⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5269 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1866 u104 104),Z6130,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z3061 127),Z7114,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4920 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5597,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2260,Z6568,Z2260,Z2260⟩,⟨(R u127 Z3300 127),(R Z7590 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1396,(R Z5753 u38 38),Z1396,Z1396⟩,⟨Z2493,Z6813,Z2493,Z2493⟩,⟨Z3575,(R Z7734 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z531 15),(R Z5164 u38 38),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5915,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u127 Z2850 127),(R (R Z6980 u70 70) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5294 u42 42) u84 84) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1919,Z6254,Z1919,Z1919⟩,⟨Z3124,Z7144,Z3124,Z3124⟩,(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4968 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1268,(R (R Z5637 u42 42) u106 106),Z1268,Z1268⟩,⟨Z2338,(R (R Z6646 u104 104) u118 118),Z2338,Z2338⟩,⟨Z3372,(R Z7634 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z374 u24 24),(R Z5069 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1452,Z5778,Z1452,Z1452⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z6832 u94 94) u104 104),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3619,(R Z7802 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z588,(R Z5210 u84 84),Z588,Z588⟩,⟨Z1796,Z6016,Z1796,Z1796⟩,⟨(R u113 Z2940 113),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3842⟩,⟨⟨(R u15 Z761 15),Z5461,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2025 u104 104),Z6404,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3195,(R Z7332 u94 94),Z3195,Z3195⟩,Z4838⟩⟩,⟨⟨⟨Z166,(R Z4990 u76 76),Z166,Z166⟩,⟨Z1300,(R (R Z5690 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2376,(R Z6713 u70 70),Z2376,Z2376⟩,⟨Z3432,Z7666,Z3432,Z3432⟩⟩,⟨⟨(R u65 Z437 65),Z5114,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,(R Z5803 u38 38),Z1516,Z1516⟩,⟨(R u124 (R u116 Z2678 116) 124),(R (R Z6867 u104 104) u118 118),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,Z3665⟩,⟨⟨(R u79 Z659 79),(R Z5243 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1825,(R (R Z6075 u70 70) u104 104),Z1825,Z1825⟩,⟨(R (R Z2991 u42 42) u60 60),(R Z7077 u85 85),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩,(R (R Z4053 u76 76) u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5521,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2095,(R Z6452 u94 94),Z2095,Z2095⟩,⟨(R u63 Z3238 63),(R (R Z7423 u85 85) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4900,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),Z5565,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,(R Z6532 u94 94),Z2229,Z2229⟩,⟨(R u63 Z3268 63),(R Z7479 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z5017 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1371,(R (R Z5732 u42 42) u106 106),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6781 u85 85),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3522,(R (R Z7705 u94 94) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z502,Z5147,Z502,Z502⟩,⟨(R u88 Z1649 88),(R (R Z5840 u42 42) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2811 63),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3735⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5277 u38 38) u84 84),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1896 u38 38),(R Z6144 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u124 Z3101 124),(R Z7119 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4925 u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5601 u42 42) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u124 Z2274 124),Z6583,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3320,(R Z7598 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1402,(R Z5757 u38 38),Z1402,Z1402⟩,⟨(R Z2504 u104 104),Z6819,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3591,(R (R Z7752 u104 104) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z556 79),Z5169,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1751,Z5982,Z1751,Z1751⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z6987 u70 70) u94 94),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3774⟩,⟨⟨(R u79 Z748 79),(R Z5309 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6286 u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3151 127),(R Z7154 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4972 u42 42) u76 76) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1282 u81 81),(R Z5654 u38 38),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2344,(R Z6652 u104 104),Z2344,Z2344⟩,⟨Z3378,(R Z7639 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R Z379 u24 24),Z5091,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5787,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2594,(R (R Z6837 u94 94) u118 118),Z2594,Z2594⟩,⟨Z3635,(R Z7823 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z621 15),(R Z5224 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1800,Z6028,Z1800,Z1800⟩,⟨(R u113 Z2952 113),(R Z7027 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3849⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5474 u38 38) u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2035,Z6412,Z2035,Z2035⟩,⟨Z3200,(R Z7348 u94 94),Z3200,Z3200⟩,Z4849⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4995 u42 42) u76 76) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1309 u18 18),(R Z5708 u38 38),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2383,(R Z6721 u70 70),Z2383,Z2383⟩,⟨Z3437,(R Z7672 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5120 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,(R Z5810 u38 38),Z1553,Z1553⟩,⟨Z2700,Z6877,Z2700,Z2700⟩,Z3680⟩,⟨⟨Z676,(R Z5250 u84 84),Z676,Z676⟩,⟨Z1833,(R Z6084 u70 70),Z1833,Z1833⟩,⟨(R u124 Z3004 124),Z7095,(R u124 Z3004 124),(R u124 Z3004 124)⟩,(R (R Z4343 u42 42) u106 106)⟩,⟨⟨Z922,Z5532,Z922,Z922⟩,⟨(R Z2107 u42 42),Z6474,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3249 127),(R Z7433 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4870 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4908 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1142,(R (R Z5569 u42 42) u106 106),Z1142,Z1142⟩,⟨Z2237,Z6546,Z2237,Z2237⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7571 u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R (R Z5022 u38 38) u42 42) u76 76) u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1387,(R (R Z5737 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2454,(R Z6788 u85 85),Z2454,Z2454⟩,⟨Z3540,(R (R Z7714 u94 94) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5152,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5846 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2824 63),(R Z6966 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3746⟩,⟨⟨(R u15 Z728 15),(R (R Z5284 u38 38) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1905,Z6156,Z1905,Z1905⟩,⟨(R u124 Z3110 124),(R Z7127 u94 94),(R u124 Z3110 124),(R u124 Z3110 124)⟩,Z4757⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4929 u76 76) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1256,(R Z5608 u38 38),Z1256,Z1256⟩,⟨Z2295,(R Z6603 u104 104),Z2295,Z2295⟩,⟨Z3326,(R (R Z7616 u104 104) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z346 79),(R Z5055 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1411,Z5765,Z1411,Z1411⟩,⟨(R u49 Z2511 49),Z6823,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3598,Z7762,Z3598,Z3598⟩⟩,⟨⟨Z569,(R (R Z5175 u42 42) u106 106),Z569,Z569⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5988 u94 94),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R Z6994 u70 70) u104 104),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3816⟩,⟨⟨(R u79 Z752 79),(R (R Z5436 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,(R (R Z6308 u85 85) u94 94),Z1977,Z1977⟩,⟨(R u127 Z3162 127),(R Z7165 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4783 u84 84)⟩⟩,⟨⟨⟨Z158,(R Z4978 u76 76),Z158,Z158⟩,⟨(R Z1287 u81 81),Z5660,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2351,(R Z6668 u118 118),Z2351,Z2351⟩,⟨Z3395,(R Z7645 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z406,Z5101,Z406,Z406⟩,⟨Z1501,(R Z5792 u38 38),Z1501,Z1501⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6843,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3642,(R Z7829 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z634 15),(R Z5231 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1814,(R Z6040 u70 70),Z1814,Z1814⟩,⟨(R u113 Z2958 113),(R Z7057 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩,⟨⟨(R u79 Z786 79),(R (R Z5489 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2039,Z6428,Z2039,Z2039⟩,⟨(R Z3224 u118 118),(R Z7377 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4854⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5003 u38 38) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1324,Z5713,Z1324,Z1324⟩,⟨Z2390,(R Z6730 u70 70),Z2390,Z2390⟩,⟨Z3458,(R Z7683 u118 118),Z3458,Z3458⟩⟩,⟨⟨Z455,(R Z5129 u38 38),Z455,Z455⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5817 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6889 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩,⟨⟨Z690,(R Z5258 u84 84),Z690,Z690⟩,⟨Z1846,(R Z6100 u70 70),Z1846,Z1846⟩,⟨(R u63 Z3036 63),(R Z7100 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4659 u42 42) u106 106)⟩,⟨⟨Z937,(R Z5542 u38 38),Z937,Z937⟩,⟨(R Z2130 u106 106),Z6492,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3253 127),(R (R Z7440 u85 85) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4876 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4884 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5548,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2191,(R (R Z6506 u94 94) u104 104),Z2191,Z2191⟩,⟨(R u127 Z3258 127),(R Z7452 u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z5008 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1337 u94 94),(R Z5721 u38 38),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2399 u106 106),Z6738,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3498,(R Z7692 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z480,Z5138,Z480,Z480⟩,⟨Z1606,Z5824,Z1606,Z1606⟩,⟨(R Z2775 u22 22),(R (R Z6899 u70 70) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3716⟩,⟨⟨Z697,(R Z5265 u84 84),Z697,Z697⟩,⟨(R u116 Z1858 116),Z6124,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7108,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4914 u42 42) u76 76) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1165 88),Z5587,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2247,(R Z6562 u118 118),Z2247,Z2247⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7583 u94 94),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z5032 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,Z5747,Z1393,Z1393⟩,⟨Z2478,Z6808,Z2478,Z2478⟩,⟨Z3561,(R Z7726 u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z518 15),(R Z5159 u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5857,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),(R (R Z6975 u70 70) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3760⟩,⟨⟨(R u15 Z741 15),(R Z5291 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1913,Z6244,Z1913,Z1913⟩,⟨(R u124 (R u116 Z3115 116) 124),Z7136,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,Z4765⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1264,(R (R Z5633 u42 42) u106 106),Z1264,Z1264⟩,⟨Z2327,(R Z6639 u104 104),Z2327,Z2327⟩,⟨Z3355,Z7626,Z3355,Z3355⟩⟩,⟨⟨Z360,(R Z5063 u84 84),Z360,Z360⟩,⟨(R u124 Z1433 124),(R (R Z5771 u42 42) u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2531 113),(R Z6829 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3616,(R Z7789 u118 118),Z3616,Z3616⟩⟩,⟨⟨Z585,Z5187,Z585,Z585⟩,⟨Z1787,Z6007,Z1787,Z1787⟩,⟨(R u49 Z2927 49),(R (R Z7016 u70 70) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3830⟩,⟨⟨Z758,(R (R Z5457 u42 42) u106 106),Z758,Z758⟩,⟨Z2015,(R Z6330 u85 85),Z2015,Z2015⟩,⟨Z3175,(R Z7321 u94 94),Z3175,Z3175⟩,Z4822⟩⟩,⟨⟨⟨Z163,(R (R (R Z4984 u42 42) u76 76) u106 106),Z163,Z163⟩,⟨Z1294,(R Z5679 u38 38),Z1294,Z1294⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6696 u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3417,(R Z7653 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5108 u42 42) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1510,(R (R (R Z5799 u38 38) u42 42) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2634 113),(R Z6854 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3654⟩,⟨⟨(R u79 Z656 79),(R (R Z5238 u38 38) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1820,(R Z6062 u70 70),Z1820,Z1820⟩,⟨(R (R Z2988 u42 42) u60 60),(R Z7072 u85 85),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩,Z3881⟩,⟨⟨(R Z810 u76 76),Z5510,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2050,Z6448,Z2050,Z2050⟩,⟨(R u63 Z3232 63),(R (R Z7416 u85 85) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4890,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z992 u18 18) u24 24) u52 52),(R (R Z5559 u42 42) u106 106),(R (R (R Z992 u18 18) u24 24) u52 52),(R (R (R Z992 u18 18) u24 24) u52 52)⟩,⟨Z2218,(R Z6516 u94 94),Z2218,Z2218⟩,⟨Z3264,(R (R Z7470 u85 85) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z5013 u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1366,Z5728,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6747,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3514,(R Z7697 u94 94),Z3514,Z3514⟩⟩,⟨⟨(R Z484 u42 42),Z5143,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1629,Z5836,Z1629,Z1629⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6936 u70 70) u85 85),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3729⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5270 u42 42) u84 84) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1871,Z6132,Z1871,Z1871⟩,⟨(R u127 Z3062 127),(R Z7116 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4742 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4922 u76 76) u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5598,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2264 u42 42),(R Z6575 u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3317,Z7592,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1397,(R (R (R Z5754 u38 38) u42 42) u106 106),Z1397,Z1397⟩,⟨(R Z2501 u104 104),(R Z6816 u118 118),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3585,Z7736,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5165 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1735 u38 38),Z5960,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6981 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3764⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1922,Z6256,Z1922,Z1922⟩,⟨(R u63 Z3127 63),(R Z7150 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4773 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4969 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1271,Z5639,Z1271,Z1271⟩,⟨Z2339,(R (R Z6647 u104 104) u118 118),Z2339,Z2339⟩,⟨Z3373,(R Z7635 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R Z376 u24 24),(R Z5072 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1470,Z5779,Z1470,Z1470⟩,⟨(R u49 Z2546 49),(R Z6833 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3620,(R Z7818 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z589,(R (R Z5213 u38 38) u84 84),Z589,Z589⟩,⟨Z1797,(R Z6022 u118 118),Z1797,Z1797⟩,⟨(R u113 Z2943 113),(R (R Z7021 u70 70) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3845⟩,⟨⟨(R u15 Z762 15),(R Z5464 u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2027 u104 104),(R Z6406 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3196,Z7333,Z3196,Z3196⟩,Z4839⟩⟩,⟨⟨⟨Z167,(R Z4991 u76 76),Z167,Z167⟩,⟨Z1301,(R (R Z5692 u42 42) u106 106),Z1301,Z1301⟩,⟨Z2377,(R Z6718 u70 70),Z2377,Z2377⟩,⟨Z3433,(R Z7667 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z440 65),Z5115,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1519,(R Z5804 u38 38),Z1519,Z1519⟩,⟨(R u124 (R u116 Z2681 116) 124),(R Z6868 u104 104),(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,Z3666⟩,⟨⟨(R u79 Z660 79),(R Z5244 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1827,(R Z6078 u70 70),Z1827,Z1827⟩,⟨(R u124 Z2992 124),(R Z7078 u85 85),(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4133⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5522,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z2096,Z6454,Z2096,Z2096⟩,⟨(R u63 Z3241 63),(R Z7424 u85 85),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4902,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),(R (R Z5566 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2230,Z6535,Z2230,Z2230⟩,⟨(R u63 Z3272 63),(R (R Z7481 u85 85) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z5018 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1375,(R (R Z5733 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6782 u85 85) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3524,(R Z7707 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R Z506 u76 76),Z5149,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1655 u94 94),(R (R Z5842 u42 42) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2814 63),(R (R Z6960 u70 70) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1899,Z6148,Z1899,Z1899⟩,⟨(R u124 (R u116 Z3105 116) 124),(R (R Z7121 u94 94) u104 104),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4926 u76 76) u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5604,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u124 Z2276 124),Z6584,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3321,Z7604,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z341 79),(R Z5046 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1405,(R Z5758 u38 38),Z1405,Z1405⟩,⟨(R Z2505 u104 104),Z6820,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3593,(R Z7753 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5172 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1759 u106 106) u114 114),Z5984,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R Z2883 u24 24),(R (R Z6988 u70 70) u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3810⟩,⟨⟨(R u79 Z749 79),(R (R Z5424 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z6290,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3152 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R Z4777 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨Z139,(R Z4974 u76 76),Z139,Z139⟩,⟨(R Z1283 u81 81),Z5655,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2345,Z6654,Z2345,Z2345⟩,⟨Z3380,(R (R Z7641 u94 94) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u88 Z385 88),(R Z5093 u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R (R Z5789 u38 38) u42 42) u106 106),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2609 49),(R Z6838 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3637,(R (R Z7825 u104 104) u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z622 15),(R Z5225 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,(R Z6030 u70 70),Z1808,Z1808⟩,⟨(R u113 Z2953 113),(R (R Z7029 u70 70) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩,⟨⟨(R u15 Z766 15),(R Z5480 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2036,Z6416,Z2036,Z2036⟩,⟨Z3201,(R (R Z7351 u94 94) u118 118),Z3201,Z3201⟩,(R Z4850 u38 38)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4998 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u82 Z1316 82),Z5709,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2384,(R (R Z6724 u70 70) u104 104),Z2384,Z2384⟩,⟨Z3439,Z7677,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z449 65),Z5126,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5811 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6883 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3684⟩,⟨⟨Z682,(R (R (R Z5251 u42 42) u84 84) u106 106),Z682,Z682⟩,⟨Z1836,(R Z6088 u70 70),Z1836,Z1836⟩,⟨(R (R Z3016 u106 106) u114 114),(R Z7096 u94 94),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,(R (R Z4525 u42 42) u106 106)⟩,⟨⟨Z924,(R Z5533 u38 38),Z924,Z924⟩,⟨Z2121,Z6476,Z2121,Z2121⟩,⟨(R u127 Z3250 127),(R (R Z7434 u85 85) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4871 u38 38)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4909 u76 76),Z35,Z35⟩,⟨(R Z1153 u24 24),(R (R Z5571 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2238,Z6548,Z2238,Z2238⟩,⟨(R u127 Z3292 127),Z7573,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5023 u38 38) u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1388,Z5739,Z1388,Z1388⟩,⟨Z2465,(R (R Z6791 u85 85) u118 118),Z2465,Z2465⟩,⟨Z3553,(R (R (R Z7716 u94 94) u104 104) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5153,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5847 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z6969 u70 70) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3747⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1906,(R Z6164 u118 118),Z1906,Z1906⟩,⟨(R u124 (R u116 Z3111 116) 124),Z7128,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,Z4758⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1257,(R (R Z5610 u42 42) u106 106),Z1257,Z1257⟩,⟨Z2300,(R Z6631 u104 104),Z2300,Z2300⟩,⟨Z3328,(R Z7617 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z349,(R Z5059 u84 84),Z349,Z349⟩,⟨(R Z1420 u60 60),Z5767,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u49 Z2514 49),Z6824,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3602,(R Z7768 u118 118),Z3602,Z3602⟩⟩,⟨⟨Z574,(R (R Z5177 u42 42) u106 106),Z574,Z574⟩,⟨Z1765,Z5991,Z1765,Z1765⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R Z6999 u70 70) u118 118),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3817⟩,⟨⟨(R u79 Z753 79),Z5443,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1978,(R Z6310 u85 85),Z1978,Z1978⟩,⟨(R u127 Z3163 127),Z7166,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4806 u42 42) u106 106)⟩⟩,⟨⟨⟨Z159,(R Z4979 u76 76),Z159,Z159⟩,⟨Z1288,Z5662,Z1288,Z1288⟩,⟨Z2352,Z6672,Z2352,Z2352⟩,⟨Z3397,Z7646,Z3397,Z3397⟩⟩,⟨⟨(R u1 Z408 1),Z5103,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1503,(R Z5793 u38 38),Z1503,Z1503⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6846 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3644,(R (R Z7832 u104 104) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z645 79),(R Z5234 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1815,(R Z6052 u70 70),Z1815,Z1815⟩,⟨Z2961,(R Z7061 u104 104),Z2961,Z2961⟩,Z3874⟩,⟨⟨(R u79 Z787 79),(R (R Z5490 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2040,Z6430,Z2040,Z2040⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7381 u104 104) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,Z4855⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5004 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u82 Z1328 82),Z5714,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2394,(R Z6733 u85 85),Z2394,Z2394⟩,⟨Z3460,Z7684,Z3460,Z3460⟩⟩,⟨⟨Z459,(R (R Z5131 u42 42) u106 106),Z459,Z459⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5818 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z6890 u70 70) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩,⟨⟨Z691,(R (R Z5259 u38 38) u84 84),Z691,Z691⟩,⟨(R u116 Z1847 116),Z6106,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u63 Z3037 63),Z7102,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4660 u42 42) u106 106)⟩,⟨⟨Z941,Z5543,Z941,Z941⟩,⟨(R Z2131 u106 106),(R Z6494 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3254 127),(R (R Z7443 u85 85) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26665 ok26665)
